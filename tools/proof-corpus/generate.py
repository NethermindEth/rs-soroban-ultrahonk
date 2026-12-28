#!/usr/bin/env python3
"""Generate extra bb proofs for the circuits in this repository, or check a generated set.

The committed fixtures are never changed. README.md next to this file has examples.
"""

import argparse
import json
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CIRCUITS = ROOT / "circuits"
INSTALLER = ROOT / "scripts/install_toolchain.sh"
REFERENCE_TOOL = ROOT / "tools/bb-reference"
MANIFEST = "manifest.json"

# Fixture file stem -> bb target.
FLAVOURS = {"non_zk": "evm-no-zk", "zk": "evm"}
HARNESSES = {"non_zk": "Reference.t.sol", "zk": "ReferenceZK.t.sol"}
# Tool -> (version key in the toolchain file, text before the version in `--version`).
TOOLS = {
    "nargo": ("NOIR_VERSION", "nargo version = "),
    "bb": ("BB_VERSION", ""),
    "forge": ("FOUNDRY_VERSION", "forge Version: "),
}
# The scalar field of BN254, which is Noir's Field.
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
# Tried before random values: the ends of the range, then small, byte, sign-bit and
# alternating-bit patterns.
EDGE_VALUES = (0, -1, -2, 2, 255, 1 << 15, 0xAAAA)


class Failure(Exception):
    """An error to print without a traceback."""


def run(cwd, *args, env=None):
    proc = subprocess.run(
        [str(a) for a in args],
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if proc.returncode:
        raise Failure(f"{shlex.join(map(str, args))} failed in {cwd}\n{proc.stdout}")
    return proc.stdout


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


# Toolchain


def pinned_versions():
    pairs = re.findall(r"^(\w+)=(\S+)$", (ROOT / "toolchain").read_text(), re.MULTILINE)
    return dict(pairs)


def find_tools(names):
    """Paths of the pinned tools, from NARGO, BB and FORGE if set, else from the installer."""
    paths = {name: os.environ.get(name.upper()) for name in names}
    missing = [name for name, path in paths.items() if not path]
    if missing:
        proc = subprocess.run(
            ["bash", str(INSTALLER), "env", *missing], stdout=subprocess.PIPE, text=True
        )
        if proc.returncode:
            raise Failure("could not install the pinned toolchain")
        for line in proc.stdout.splitlines():
            name, path = shlex.split(line)[1].split("=", 1)
            paths[name.lower()] = path
    versions = pinned_versions()
    for name, path in paths.items():
        key, prefix = TOOLS[name]
        found = run(ROOT, path, "--version").splitlines()[0]
        if found != prefix + versions[key]:
            raise Failure(f"{path} reports '{found}', toolchain pins {versions[key]}")
    return paths


# Circuit inputs


def toml(**fields):
    return "".join(f"{k} = {json.dumps(v)}\n" for k, v in fields.items())


def committed_inputs(name):
    return tomllib.loads((CIRCUITS / name / "Prover.toml").read_text())


def simple_circuit(_, x, i):
    return toml(x=str((x + i) % P), y=str(x))


def fib_chain(_, x, i):
    y = (x + i + 1) % P
    return toml(a0=str(x), a1=str(y), out=str((55 * x + 89 * y) % P))


def many_pubs(_, x, i):
    return toml(**{f"p{j}": str((x + j * (i + 1)) % P) for j in range(18)})


def small_int(_, x, __):
    return toml(x=x)


def coverage(_, x, i):
    fields = committed_inputs("coverage")
    fields.update(i=i % 4, j=(i // 4) % 4, x=str(x))
    return toml(**fields)


def identity(job, x, _):
    source = (
        "use poseidon::poseidon2::Poseidon2;\n"
        "fn main(preimage: Field) {\n"
        "    println(Poseidon2::hash([preimage], 1));\n"
        "}\n"
    )
    return job.with_outputs("identity", source, {"preimage": str(x)}, ["hash"])


def tornado(job, x, i):
    # The circuit itself, printing the public values that it would otherwise check.
    source = (CIRCUITS / "tornado/src/main.nr").read_text()
    for old, new in (
        ("    root: pub Field,\n", ""),
        ("    nullifier_hash: pub Field,\n", ""),
        ("assert(nf == nullifier_hash);", "println(nf);"),
        ("assert(computed_root == root);", "println(computed_root);"),
    ):
        if source.count(old) != 1:
            raise Failure(f"tornado: expected one '{old.strip()}' in main.nr; update {__file__}")
        source = source.replace(old, new)
    fields = {
        "nullifier": str(x),
        "secret": str((x + i) % P),
        "path_siblings": committed_inputs("tornado")["path_siblings"],
        "path_bits": [str((x >> k) & 1) for k in range(20)],
    }
    return job.with_outputs("tornado", source, fields, ["nullifier_hash", "root"])


def recursive(job, x, i):
    # bb's in-circuit verifier needs an inner proof with the Poseidon2 transcript.
    inner = job.project("simple_circuit")
    job.execute(inner, simple_circuit(job, x, i))
    job.bb(
        inner, "prove", "-t", "noir-recursive-no-zk", "-b", "target/simple_circuit.json",
        "-w", "target/simple_circuit.gz", "--write_vk", "--output_format", "json",
        "-o", "target/inner",
    )
    vk, proof, public = (
        json.loads((inner / f"target/inner/{file}.json").read_text())
        for file in ("vk", "proof", "public_inputs")
    )
    return toml(
        verification_key=vk["vk"],
        proof=proof["proof"],
        public_inputs=public["public_inputs"],
        key_hash=vk["hash"],
    )


# Circuit -> (function that writes Prover.toml, smallest value, one past the largest value).
# A function gets the job, a value from that range and the case number, which starts at 1.
GENERATORS = {
    "coverage": (coverage, 0, P),
    "fib_chain": (fib_chain, 0, P),
    "identity": (identity, 0, P),
    "lookup_heavy": (small_int, 1, 1 << 32),
    "many_pubs": (many_pubs, 0, P),
    "range_heavy": (small_int, 0, 999_901),
    "recursive": (recursive, 0, P),
    "simple_circuit": (simple_circuit, 0, P),
    "tornado": (tornado, 0, P),
}
# small_circuit accepts one input. Only its ZK proofs, which bb randomizes, can differ.
SINGLE_INPUT = {"small_circuit"}


def sample_values(name, seed, count, random_only):
    """`count` distinct values. A larger count keeps the values of a smaller one."""
    _, low, high = GENERATORS[name]
    if count > high - low:
        raise Failure(f"{name} has only {high - low} different inputs")
    rng = random.Random(f"{seed}:{name}")
    edges = [] if random_only else [v % high if v < 0 else v for v in EDGE_VALUES]
    values = [v for v in edges if low <= v < high][:count]
    seen = set(values)
    while len(values) < count:
        value = rng.randrange(low, high)
        if value not in seen:
            seen.add(value)
            values.append(value)
    return values


# Generation


class Job:
    """Generates the cases of one circuit in a scratch directory."""

    def __init__(self, name, args, tools, work):
        self.name = name
        self.args = args
        self.tools = tools
        self.work = work
        self.env = dict(os.environ)
        if args.threads:
            self.env["HARDWARE_CONCURRENCY"] = str(args.threads)

    def bb(self, cwd, *args):
        return run(cwd, self.tools["bb"], *args, env=self.env)

    def project(self, name, parent=None):
        """A scratch copy of a circuit, so builds never touch circuits/."""
        path = (parent or self.work) / name
        if not path.exists():
            path.mkdir(parents=True)
            shutil.copytree(CIRCUITS / name / "src", path / "src")
            shutil.copyfile(CIRCUITS / name / "Nargo.toml", path / "Nargo.toml")
        return path

    def execute(self, path, inputs):
        (path / "Prover.toml").write_text(inputs)
        return run(path, self.tools["nargo"], "execute")

    def with_outputs(self, name, source, fields, outputs):
        """Adds the field values that the helper program `source` prints for `fields`."""
        path = self.project(name, self.work / "outputs")
        (path / "src/main.nr").write_text(source)
        printed = self.execute(path, toml(**fields)).splitlines()
        values = [line for line in printed if line.startswith("0x")]
        if len(values) != len(outputs):
            raise Failure(f"{name}: expected {len(outputs)} printed values, got {len(values)}")
        return toml(**fields, **dict(zip(outputs, values)))

    def inputs(self):
        """Yields the Prover.toml text of each case."""
        if self.args.inputs:
            for path in self.args.inputs:
                yield path.read_text()
        elif self.name in SINGLE_INPUT:
            text = (CIRCUITS / self.name / "Prover.toml").read_text()
            yield from [text] * self.args.cases
        else:
            make = GENERATORS[self.name][0]
            values = sample_values(
                self.name, self.args.seed, self.args.cases, self.args.random_only
            )
            for i, value in enumerate(values, 1):
                yield make(self, value, i)

    def generate(self):
        name, dest = self.name, self.args.out / self.name
        flavours = flavours_for(name, self.args)
        dest.mkdir()
        path = self.project(name)
        run(path, self.tools["nargo"], "compile")
        package = tomllib.loads((path / "Nargo.toml").read_text())["package"]["name"]
        acir, witness = f"target/{package}.json", f"target/{package}.gz"
        vk = dest / "vk"
        shutil.copyfile(CIRCUITS / name / "fixtures/vk", vk)
        for flavour in flavours:
            target = FLAVOURS[flavour]
            self.bb(path, "write_vk", "-t", target, "-b", acir, "-o", target)
            if digest(path / target / "vk") != digest(vk):
                raise Failure(f"{name}: the {flavour} key differs from fixtures/vk")

        for i, inputs in enumerate(self.inputs(), 1):
            case = dest / f"{i:03}"
            case.mkdir()
            (case / "Prover.toml").write_text(inputs)
            self.execute(path, inputs)
            public = case / "public_inputs"
            for flavour in flavours:
                target = FLAVOURS[flavour]
                self.bb(
                    path, "prove", "-t", target, "-b", acir, "-w", witness, "-k", vk, "-o", target
                )
                fresh = path / target / "public_inputs"
                if public.exists() and digest(public) != digest(fresh):
                    raise Failure(f"{case}: the flavours have different public inputs")
                shutil.copyfile(fresh, public)
                proof = case / f"{flavour}.proof"
                shutil.copyfile(path / target / "proof", proof)
                verify(self.tools["bb"], proof, self.env)
            print(f"{name}/{i:03}: {', '.join(flavours)}", flush=True)
        if self.args.references:
            for flavour in flavours:
                self.references(flavour)

    def references(self, flavour):
        """Writes <flavour>.reference.json for every case, compiling the harness once."""
        dest = self.args.out / self.name
        build = self.work / f"reference-{flavour}"
        for sub in ("in", "out", "src", "test"):
            (build / sub).mkdir(parents=True)
        shutil.copy(REFERENCE_TOOL / "foundry.toml", build)
        for file in ("Common.sol", HARNESSES[flavour]):
            shutil.copy(REFERENCE_TOOL / "harness" / file, build / "test")
        self.bb(
            build, "write_solidity_verifier", "-t", FLAVOURS[flavour], "-k", dest / "vk",
            "-o", build / "src/HonkVerifier.sol",
        )
        shutil.copy(dest / "vk", build / "in")
        env = dict(self.env, REF_CIRCUIT=self.name, REF_BB_VERSION=pinned_versions()["BB_VERSION"])
        for proof in sorted(dest.glob(f"*/{flavour}.proof")):
            shutil.copyfile(proof, build / "in/proof")
            shutil.copy(proof.parent / "public_inputs", build / "in")
            run(
                build, self.tools["forge"], "test", "--root", build,
                "--match-test", "testDumpReference", env=env,
            )
            shutil.move(build / "out/reference.json", proof.with_suffix(".reference.json"))
        print(f"{self.name}: {flavour} reference values", flush=True)


def verify(bb, proof, env=None):
    run(
        ROOT, bb, "verify", "-t", FLAVOURS[proof.stem], "-k", proof.parent.parent / "vk",
        "-p", proof, "-i", proof.parent / "public_inputs", env=env,
    )


def flavours_for(name, args):
    if name in SINGLE_INPUT:
        return [f for f in args.flavours if f == "zk"]
    return args.flavours


def checksums(out):
    files = (p for p in sorted(out.rglob("*")) if p.is_file() and p != out / MANIFEST)
    return {p.relative_to(out).as_posix(): digest(p) for p in files}


def source_state():
    """The checked-out commit and whether the generator's inputs differ from it.

    Both are None without git or outside this repository's checkout, such as in an archive.
    """
    inputs = ("circuits", "toolchain", "tools/proof-corpus", "tools/bb-reference")
    try:
        top, commit = run(ROOT, "git", "rev-parse", "--show-toplevel", "HEAD").splitlines()
        if Path(top).resolve() != ROOT:
            return None, None
        return commit, bool(run(ROOT, "git", "status", "--porcelain", "--", *inputs).strip())
    except (Failure, FileNotFoundError):
        return None, None


def write_manifest(args, commit, modified):
    versions = pinned_versions()
    files = checksums(args.out)
    data = {
        "sourceCommit": commit,
        "sourceModified": modified,
        "versions": {
            "noir": versions["NOIR_VERSION"],
            "bb": versions["BB_VERSION"],
            "poseidon": versions["POSEIDON_COMMIT"],
        },
        "seed": None if args.inputs else args.seed,
        "randomOnly": args.random_only,
        "casesPerCircuit": args.cases,
        "proofCounts": {f: sum(p.endswith(f"/{f}.proof") for p in files) for f in FLAVOURS},
        "sha256": files,
    }
    (args.out / MANIFEST).write_text(json.dumps(data, indent=2) + "\n")


def generate(args):
    if args.seed is None:
        args.seed = random.SystemRandom().randrange(1 << 32)
    if args.inputs:
        if not args.circuits or len(args.circuits) != 1:
            raise Failure("--inputs needs exactly one --circuit")
        args.cases = len(args.inputs)
    names = list(dict.fromkeys(args.circuits or sorted({*GENERATORS, *SINGLE_INPUT})))
    args.flavours = [f for f in FLAVOURS if args.flavour in (f, "both")]
    # Names become part of the output and scratch paths, so a path given as a name would
    # write the inputs somewhere else.
    known = {path.name for path in CIRCUITS.iterdir() if (path / "Nargo.toml").is_file()}
    for name in names:
        if name not in known:
            raise Failure(f"no circuit named {name!r}; choose from {', '.join(sorted(known))}")
        if not (CIRCUITS / name / "fixtures/vk").is_file():
            raise Failure(f"circuits/{name} has no fixtures/vk; build the circuit first")
        if not args.inputs and name not in SINGLE_INPUT:
            if name not in GENERATORS:
                raise Failure(f"no input generator for {name}; add one or pass --inputs")
            sample_values(name, args.seed, args.cases, args.random_only)

    default = HERE / "out" / (f"{names[0]}-inputs" if args.inputs else f"seed-{args.seed}")
    args.out = (args.out or default).resolve()
    taken = Failure(f"{args.out} already exists; choose another --out or remove it")
    if args.out.exists():
        raise taken

    total = 0
    for name in list(names):
        flavours = flavours_for(name, args)
        total += len(flavours) * args.cases
        print(f"{name}: {args.cases if flavours else 0} cases ({', '.join(flavours) or 'none'})")
        if not flavours:
            print(f"{name}: skipped, a new non-ZK proof would equal the committed one")
            names.remove(name)
    print(f"{total} proofs, seed {'unused' if args.inputs else args.seed}, output {args.out}")
    if not total:
        raise Failure("nothing to generate")
    if args.dry_run:
        return

    tools = find_tools(["nargo", "bb", *(["forge"] if args.references else [])])
    source = source_state()
    if source[0] is None:
        print("not a git checkout: the manifest will not record a source commit")
    # Creating the directory claims it: of two runs that pass the check above, one fails here.
    args.out.parent.mkdir(parents=True, exist_ok=True)
    try:
        args.out.mkdir()
    except FileExistsError:
        raise taken from None

    def build(name):
        with tempfile.TemporaryDirectory(prefix="proof-corpus-") as work:
            Job(name, args, tools, Path(work)).generate()

    with ThreadPoolExecutor(args.jobs) as pool:
        futures = [pool.submit(build, name) for name in names]
        try:
            for future in futures:
                future.result()
        except BaseException:
            pool.shutdown(wait=False, cancel_futures=True)
            raise
    # Written last, so an interrupted run has no manifest and fails `check`.
    write_manifest(args, *source)
    print(f"wrote {args.out}")


def check(args):
    out = args.dir.resolve()
    if not (out / MANIFEST).is_file():
        raise Failure(f"{out} has no {MANIFEST}: not a generated set, or an interrupted run")
    expected = json.loads((out / MANIFEST).read_text())["sha256"]
    actual = checksums(out)
    wrong = sorted(p for p in expected.keys() | actual.keys() if expected.get(p) != actual.get(p))
    if wrong:
        raise Failure("missing, changed or unexpected files:\n  " + "\n  ".join(wrong))
    if args.verify:
        bb = find_tools(["bb"])["bb"]
        for proof in sorted(out.glob("*/*/*.proof")):
            verify(bb, proof)
    count = sum(p.endswith(".proof") for p in actual)
    print(f"{count} proofs: checksums match{', bb accepts them' if args.verify else ''}")


# Command line


def positive(text):
    value = int(text)
    if value < 1:
        raise argparse.ArgumentTypeError("must be at least 1")
    return value


def existing_file(text):
    path = Path(text).resolve()
    if not path.is_file():
        raise argparse.ArgumentTypeError(f"no such file: {text}")
    return path


def parse_args():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    commands = parser.add_subparsers(dest="command", required=True)

    gen = commands.add_parser("generate", help="generate and verify new proofs")
    gen.set_defaults(func=generate)
    gen.add_argument(
        "-c", "--circuit", dest="circuits", action="append", metavar="NAME",
        help="circuit to prove; repeat for more (default: all)",
    )
    gen.add_argument(
        "-f", "--flavour", choices=[*FLAVOURS, "both"], default="both", help="default: both"
    )
    gen.add_argument(
        "-n", "--cases", type=positive, default=3, help="cases per circuit (default: 3)"
    )
    gen.add_argument("--seed", type=int, help="seed of the inputs (default: a new one)")
    gen.add_argument(
        "--random-only", action="store_true", help="skip the fixed edge values tried first"
    )
    gen.add_argument(
        "--inputs", type=existing_file, nargs="+", metavar="PROVER_TOML",
        help="prove these inputs instead, one case per file; needs one --circuit",
    )
    gen.add_argument(
        "--references", action="store_true", help="also write bb's reference values (uses forge)"
    )
    gen.add_argument("-o", "--out", type=Path, help="new directory (default: out/seed-<seed>)")
    gen.add_argument(
        "-j", "--jobs", type=positive, default=1, help="circuits built at once (default: 1)"
    )
    gen.add_argument("--threads", type=positive, help="threads per bb process (default: bb's own)")
    gen.add_argument("--dry-run", action="store_true", help="print the plan and stop")

    chk = commands.add_parser("check", help="check a generated set against its manifest")
    chk.set_defaults(func=check)
    chk.add_argument("dir", type=Path)
    chk.add_argument("--verify", action="store_true", help="also verify every proof with bb")
    return parser.parse_args()


def main():
    args = parse_args()
    try:
        args.func(args)
    except Failure as error:
        sys.exit(f"error: {error}")
    except KeyboardInterrupt:
        sys.exit("interrupted")


if __name__ == "__main__":
    main()
