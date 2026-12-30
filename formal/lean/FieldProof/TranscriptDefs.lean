import FieldProof.PublicInputsCore
/-! The model of the transcript stage: the bytes each hash call
takes and the challenge each call gives. Hash `k` since the start log `L0` returns digest `k`
of `D`, whatever it hashes, so challenge `k` is digest `k` modulo `r`. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Tx

open Sumcheck (F fv)

/-- The byte `n mod 256`. -/
def byte (n : ℕ) : U8 := ⟨BitVec.ofNat _ n⟩

theorem byte_val (n : ℕ) : (byte n).val = n % 256 := by
  simp [byte, UScalar.val]

/-- The 32 big-endian bytes of `x mod 2^256`. -/
def be32 (x : ℕ) : List U8 := (List.range 32).map fun i => byte (x / 256 ^ (31 - i))

@[simp] theorem be32_length (x : ℕ) : (be32 x).length = 32 := by simp [be32]

/-- A list of 32 bytes whose byte `i` is byte `31 - i` of `x` is `be32 x`. -/
theorem eq_be32 (l : List U8) (x : ℕ) (hl : l.length = 32)
    (h : ∀ i < 32, (l[i]!).val = x / 256 ^ (31 - i) % 256) : l = be32 x := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have hi : i < 32 := by omega
  have := h i hi
  rw [getElem!_pos l i h1] at this
  simp only [be32, List.getElem_map, List.getElem_range]
  apply UScalar.eq_of_val_eq
  rw [this, byte_val]

/-- Digest `k` of `D`: entry `k` of `D`, or zeros past its end. -/
def dig (D : Slice (Array U8 32#usize)) (k : ℕ) : Array U8 32#usize :=
  if k < D.length then D.val[k]! else Array.repeat 32#usize 0#u8

/-- Challenge `k`: digest `k` as a big-endian number, modulo `r`. -/
def chal (D : Slice (Array U8 32#usize)) (k : ℕ) : ℕ := Consistency.Core.beNum (dig D k) % r

theorem chal_lt (D : Slice (Array U8 32#usize)) (k : ℕ) : chal D k < r :=
  Nat.mod_lt _ (by unfold r; norm_num)

/-- Words `o .. o + c` of the proof bytes `pf`. -/
def seg (pf : List U8) (o c : ℕ) : List U8 := (pf.drop (32 * o)).take (32 * c)

theorem seg_append (pf : List U8) (o a b : ℕ) :
    seg pf o a ++ seg pf (o + a) b = seg pf o (a + b) := by
  unfold seg
  rw [Nat.mul_add 32 a b, List.take_add, List.drop_drop, Nat.mul_add]

@[simp] theorem seg_zero (pf : List U8) (o : ℕ) : seg pf o 0 = [] := by simp [seg]

theorem seg_length (pf : List U8) (o c : ℕ) (h : 32 * (o + c) ≤ pf.length) :
    (seg pf o c).length = 32 * c := by
  simp only [seg, List.length_take, List.length_drop]; omega

theorem seg_length_le (pf : List U8) (o c : ℕ) : (seg pf o c).length ≤ 32 * c := by
  simp only [seg, List.length_take]; omega

/-- Setting entry `i` leaves entry `k ≠ i`. -/
theorem get_set_ne {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α) (k : ℕ)
    (h : k ≠ i.val) : (a.set i x).val[k]! = a.val[k]! := by
  have := Array.getElem!_Nat_set_ne a i k x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  exact this

/-- Setting entry `i` puts `x` there. -/
theorem get_set_eq {α : Type} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (x : α)
    (h : i.val < n.val) : (a.set i x).val[i.val]! = x := by
  simp [h]

/-- The record of the hashes since the start log: the bytes hashed so far and the length of each hash input. -/
structure M where
  log : List U8
  lens : List ℕ

/-- The record after one more hash of `x`. -/
def M.hash (m : M) (x : List U8) : M := ⟨m.log ++ x, m.lens ++ [x.length]⟩

/-- From `L0` on, hash answer `k` is digest `k` of `D`; the first hash takes `pi`; the
counters leave room for 64 more hashes. -/
def Start (D : Slice (Array U8 32#usize)) (pi : Slice U8) (L0 : host_log.HostLog) : Prop :=
  (∀ k, dig L0.answers.digests (L0.digests_used.val + k) = dig D k) ∧ L0.public_inputs = pi ∧
    pi.length + 4096 ≤ Usize.max ∧ L0.digests_used.val + 64 ≤ Usize.max ∧ L0.calls.val.length + 64 ≤ Usize.max

/-- `s` holds the fields of `L0` other than `calls` and `digests_used`. -/
def Frame (L0 s : host_log.HostLog) : Prop :=
  s.bad = L0.bad ∧ s.public_inputs = L0.public_inputs ∧ s.answers = L0.answers ∧
    s.hints = L0.hints ∧ s.points_used = L0.points_used ∧ s.pairings_used = L0.pairings_used

/-- The Keccak calls with the inputs `ins`, in order. -/
def kcalls (ins : List (alloc.vec.Vec U8)) : List host_log.Call := ins.map host_log.Call.Keccak

/-- The log `s` started at `L0` (`Start`), and since then it has appended one Keccak call
for each hash of `m`, with its input, and changed no field but `calls` and `digests_used`.
The record stays short enough for every later hash input to fit a `usize`. -/
def Rep (D : Slice (Array U8 32#usize)) (pi : Slice U8) (L0 s : host_log.HostLog) (m : M) :
    Prop :=
  Start D pi L0 ∧ Frame L0 s ∧ s.digests_used.val = L0.digests_used.val + m.lens.length ∧
    (∃ ins : List (alloc.vec.Vec U8), s.calls.val = L0.calls.val ++ kcalls ins ∧
      (ins.map (·.val)).flatten = m.log ∧ ins.map (·.val.length) = m.lens) ∧
    m.log.length ≤ pi.length + 2048 * m.lens.length

/-- The hashes of `I` answer from `D`: `R s m` says that the state `s` has made the hashes `m`, and
each of the three hash calls that the transcripts make returns the next digest of `D` and records
its input. `long` is the reference's first hash, whose input holds the public inputs `pi`. -/
structure Sim (D : Slice (Array U8 32#usize)) (pi : Slice U8) {κ : Type}
    (I : ultrahonk_core.transcript.Keccak κ) (R : κ → M → Prop) : Prop where
  small : ∀ s m, R s m → pi.length + 4096 ≤ Usize.max
  hash : ∀ s m, R s m → ∀ x : Slice U8, x.length ≤ 2048 → m.lens.length < 64 →
    I.hash s x ⦃ d s' => d = dig D m.lens.length ∧ R s' (m.hash x.val) ⦄
  long : ∀ s m, R s m → m.log.length ≤ 2048 * m.lens.length → ∀ x : Slice U8,
    x.length ≤ pi.length + 2048 → m.lens.length < 64 →
    I.hash s x ⦃ d s' => d = dig D m.lens.length ∧ R s' (m.hash x.val) ⦄
  first : ∀ s m, R s m → m.log.length ≤ 2048 * m.lens.length → ∀ (vk : Array U8 32#usize)
    (x : Slice U8), x.length ≤ 2000 → m.lens.length < 64 →
    I.hash_first s vk x ⦃ d s' =>
      d = dig D m.lens.length ∧ R s' (m.hash (vk.val ++ pi.val ++ x.val)) ⦄

/-- A round after the first: the previous challenge, then `x`. -/
def M.step (D : Slice (Array U8 32#usize)) (m : M) (x : List U8) : M :=
  m.hash (be32 (chal D (m.lens.length - 1)) ++ x)

/-- `n` sumcheck rounds of `len` words each, from word `o` of `pf`. -/
def sumM (D : Slice (Array U8 32#usize)) (pf : List U8) (o len : ℕ) (m : M) : ℕ → M
  | 0 => m
  | i + 1 => (sumM D pf o len m i).step D (seg pf (o + len * i) len)

theorem sumM_length (D : Slice (Array U8 32#usize)) (pf : List U8) (o len : ℕ) (m : M) (i : ℕ) :
    (sumM D pf o len m i).lens.length = m.lens.length + i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [sumM, M.step, M.hash, ih]; omega

/-- `1` in a ZK proof, else `0`. -/
def zb (zk : Bool) : ℕ := if zk then 1 else 0

/-- Words of the first round's tail: the pairing-point limbs, the Gemini masking commitment
of a ZK proof, w1, w2 and w3. -/
def a0 (zk : Bool) : ℕ := 14 + 2 * zb zk

/-- Words of a sumcheck univariate. -/
def ulen (zk : Bool) : ℕ := 8 + zb zk

/-- Words of the round of ρ. -/
def rholen (zk : Bool) : ℕ := 41 + 6 * zb zk

/-- The first word of the sumcheck univariates. -/
def u0 (zk : Bool) : ℕ := a0 zk + 10 + 3 * zb zk

/-- The first word of the round of ρ. -/
def e0 (zk : Bool) (n : ℕ) : ℕ := u0 zk + ulen zk * n

/-- The first word of the Gemini fold commitments. -/
def f0 (zk : Bool) (n : ℕ) : ℕ := e0 zk n + rholen zk

/-- The first word of the Gemini evaluations. -/
def g0 (zk : Bool) (n : ℕ) : ℕ := f0 zk n + 2 * (n - 1)

/-- The Shplonk quotient. -/
def h0 (zk : Bool) (n : ℕ) : ℕ := g0 zk n + n + 4 * zb zk

/-- The record of the transcript up to the sumcheck rounds. -/
def preM (D : Slice (Array U8 32#usize)) (pi pf : List U8) (zk : Bool) (V : ℕ) : M :=
  let m1 := (⟨[], []⟩ : M).hash (be32 V ++ pi ++ seg pf 0 (a0 zk))
  let m4 := (((m1.step D []).step D (seg pf (a0 zk) 6)).step D [])
  let m6 := (m4.step D (seg pf (a0 zk + 6) 4)).step D []
  if zk then m6.step D (seg pf (a0 zk + 10) 3) else m6

/-- The record of the whole transcript of a proof `pf` with `n` sumcheck rounds. -/
def model (D : Slice (Array U8 32#usize)) (pi pf : List U8) (zk : Bool) (V n : ℕ) : M :=
  let m8 := sumM D pf (u0 zk) (ulen zk) (preM D pi pf zk V) n
  (((m8.step D (seg pf (e0 zk n) (rholen zk))).step D (seg pf (f0 zk n) (2 * (n - 1)))).step D
    (seg pf (g0 zk n) (n + 4 * zb zk))).step D (seg pf (h0 zk n) 2)

end Tx
