import FieldProof.SumcheckDefs
/-! develop's 31 subrelations and their batched sum, in the field. `P k` is the evaluation of
entity `k` in bb's entity order (`Wire` in the core), `A k` the weight of subrelation `k + 1`,
and `D` the pow separator. Each definition follows `src/reference_relations.rs` term by term. -/
set_option exponentiation.threshold 600

namespace Rel
open Sumcheck

/-- The relation parameters. -/
structure Params where
  eta : F
  rlg : F
  beta : F
  gamma : F
  pid : F

/-- develop `Fr::neg_half`: `(r - 1) / 2`. -/
def NH : F := (0x183227397098d014dc2822db40c0ac2e9419f4243cdcb848a1f0fac9f8000000 : ℕ)

/-- develop `Fr::internal_matrix_diagonal`, as naturals. -/
def DGn : ℕ → ℕ
  | 0 => 0x10dc6e9c006ea38b04b1e03b4bd9490c0d03f98929ca1d7fb56821fd19d3b6e7
  | 1 => 0x0c28145b6a44df3e0149b3d0a30b3bb599df9756d4dd9b84a86b38cfb45a740b
  | 2 => 0x00544b8338791518b2c7645a50392798b21f75bb60e3596170067d00141cac15
  | _ => 0x222c01175718386f2e2e82eb122789e352e105a3b8fa852613bc534433ee428b

/-- develop `Fr::internal_matrix_diagonal`. -/
def DG (k : ℕ) : F := (DGn k : ℕ)

/-! Arithmetic: subrelations 6 and 7, without `q_arith * D`. -/

def arith6 (P : ℕ → F) : F :=
  (P 21 - 3) * (P 15 * P 29 * P 28) * NH + P 19 * P 28 + P 16 * P 29 + P 17 * P 30
    + P 20 * P 31 + P 18 + (P 21 - 1) * P 39

def arith7 (P : ℕ → F) : F :=
  (P 28 + P 31 - P 36 + P 15) * (P 21 - 2) * (P 21 - 1)

/-! Permutation: subrelations 0 to 2, without `D`. -/

def permNum (P : ℕ → F) (rp : Params) : F :=
  (P 28 + P 4 * rp.beta + rp.gamma) * (P 29 + P 5 * rp.beta + rp.gamma)
    * (P 30 + P 6 * rp.beta + rp.gamma) * (P 31 + P 7 * rp.beta + rp.gamma)

def permDen (P : ℕ → F) (rp : Params) : F :=
  (P 28 + P 0 * rp.beta + rp.gamma) * (P 29 + P 1 * rp.beta + rp.gamma)
    * (P 30 + P 2 * rp.beta + rp.gamma) * (P 31 + P 3 * rp.beta + rp.gamma)

def perm0 (P : ℕ → F) (rp : Params) : F :=
  (P 32 + P 8) * permNum P rp - (P 40 + P 9 * rp.pid) * permDen P rp

def perm1 (P : ℕ → F) : F := P 9 * P 40

def perm2 (P : ℕ → F) : F := P 8 * P 32

/-! Lookup: subrelations 3 and 5 without `D`, and 4. -/

def tableTerm (P : ℕ → F) (rp : Params) : F :=
  P 11 + rp.gamma + P 12 * rp.beta + P 13 * (rp.beta * rp.beta)
    + P 14 * (rp.beta * rp.beta) * rp.beta

def lookupTerm (P : ℕ → F) (rp : Params) : F :=
  (P 28 + rp.gamma + P 16 * P 36) + (P 29 + P 15 * P 37) * rp.beta
    + (P 30 + P 18 * P 38) * (rp.beta * rp.beta) + P 17 * (rp.beta * rp.beta) * rp.beta

def lookup3 (P : ℕ → F) (rp : Params) : F :=
  lookupTerm P rp * tableTerm P rp * P 33 - (P 35 + P 10 - P 35 * P 10)

def lookup4 (P : ℕ → F) (rp : Params) : F :=
  P 10 * (P 33 * tableTerm P rp) - P 34 * (P 33 * lookupTerm P rp)

def lookup5 (P : ℕ → F) : F := P 35 * P 35 - P 35

/-! Delta range: subrelations 8 to 11, without `q_range * D`. -/

def rangeCheck (d : F) : F := d * (d + -1) * (d + -2) * (d + -3)

/-! Elliptic: subrelations 12 and 13, without `q_elliptic * D`. -/

def xAdd (P : ℕ → F) : F :=
  (P 37 + P 36 + P 29) * (P 36 - P 29) * (P 36 - P 29) - P 39 * P 39 - P 30 * P 30
    + P 30 * P 39 * P 19 + P 30 * P 39 * P 19

def yAdd (P : ℕ → F) : F :=
  (P 30 + P 38) * (P 36 - P 29) + (P 37 - P 29) * (P 39 * P 19 - P 30)

def xDouble (P : ℕ → F) : F :=
  (P 37 + P 29 + P 29) * (P 30 * P 30 + P 30 * P 30 + (P 30 * P 30 + P 30 * P 30))
    - (P 30 * P 30 + 17) * P 29 * 9

def yDouble (P : ℕ → F) : F :=
  (P 29 + P 29 + P 29) * P 29 * (P 29 - P 37) - (P 30 + P 30) * (P 30 + P 38)

def ell12 (P : ℕ → F) : F := xAdd P * (1 - P 15) + xDouble P * P 15

def ell13 (P : ℕ → F) : F := yAdd P * (1 - P 15) + yDouble P * P 15

/-! Memory: subrelations 14 to 19, without `q_memory * D`. -/

def prc (P : ℕ → F) (e : F) : F := P 30 * (e * e * e) + P 29 * (e * e) + P 28 * e + P 18

def omid (P : ℕ → F) : F := (P 36 - P 28) * -1 + 1

def imono (P : ℕ → F) : F := (P 36 - P 28) * (P 36 - P 28 - 1)

def ngat (P : ℕ → F) (e : F) : F := P 39 - (P 38 * (e * e * e) + P 37 * (e * e) + P 36 * e)

def mem14 (P : ℕ → F) (e : F) : F :=
  (prc P e - P 31) * (P 19 * P 16) + (omid P * (P 37 - P 29) - P 30) * (P 20 * P 19)
    + (prc P e - P 31) * (P 15 * P 19)
    + (P 31 - prc P e) * (P 31 - prc P e - 1) * P 17

def mem15 (P : ℕ → F) : F := omid P * (P 39 - P 31) * (P 19 * P 16)

def mem16 (P : ℕ → F) : F := imono P * (P 19 * P 16)

def mem17 (P : ℕ → F) (e : F) : F := omid P * (P 38 - P 30) * (ngat P e * -1 + 1) * P 17

def mem18 (P : ℕ → F) : F := imono P * P 17

def mem19 (P : ℕ → F) (e : F) : F := (ngat P e * ngat P e - ngat P e) * P 17

/-! ROM logup: subrelation 20 without `q_memory * D`, and 21 without `q_memory`. -/

def rom20 (P : ℕ → F) (rp : Params) : F :=
  (P 16 * (1 - P 19) + P 20 * (1 - P 19))
    * (P 31 * (rp.rlg + P 28 + P 29 * rp.eta + P 18 * (rp.eta * rp.eta)) - 1)

def rom21 (P : ℕ → F) : F := (P 20 * (1 - P 19) - P 16 * (1 - P 19) * P 30) * P 31

/-! Non-native field: subrelation 22, without `q_nnf * D`. -/

def LS : F := (2 ^ 68 : ℕ)

def SL : F := (2 ^ 14 : ℕ)

def nnf22 (P : ℕ → F) : F :=
  ((P 28 * P 37 + P 36 * P 29) * LS + P 36 * P 37 - (P 30 + P 31)) * P 17
      + ((P 28 * P 31 + P 29 * P 30 - P 38) * LS - P 39 + (P 28 * P 37 + P 36 * P 29)) * P 20
      + ((P 28 * P 37 + P 36 * P 29) * LS + P 36 * P 37 + P 31 - (P 38 + P 39)) * P 15
    |> (· * P 16)
    |> (· + ((((P 37 * SL + P 36) * SL + P 30) * SL + P 29) * SL + P 28 - P 31) * P 20 * P 17
          + ((((P 38 * SL + P 37) * SL + P 36) * SL + P 31) * SL + P 30 - P 39) * P 15 * P 17)

/-! Poseidon2: subrelations 23 to 30, without `q_poseidon2_* * D`. -/

def sb (x : F) : F := x ^ 5

def extV (P : ℕ → F) : ℕ → F :=
  let u1 := sb (P 28 + P 19); let u2 := sb (P 29 + P 16)
  let u3 := sb (P 30 + P 17); let u4 := sb (P 31 + P 20)
  let t0 := u1 + u2; let t1 := u3 + u4
  let t2 := u2 + u2 + t1; let t3 := u4 + u4 + t0
  let v4 := t1 + t1 + (t1 + t1) + t3; let v2 := t0 + t0 + (t0 + t0) + t2
  fun | 0 => t3 + v2 | 1 => v2 | 2 => t2 + v4 | _ => v4

def ext (P : ℕ → F) (i : ℕ) : F := extV P i - P (36 + i)

def intSum (P : ℕ → F) : F := sb (P 28 + P 19) + P 29 + P 30 + P 31

def int (P : ℕ → F) (i : ℕ) : F :=
  (if i = 0 then sb (P 28 + P 19) else P (28 + i)) * DG i + intSum P - P (36 + i)

/-! The slots and their batched sum. -/

/-- develop's subrelation `k`. -/
def slot (P : ℕ → F) (rp : Params) (D : F) : ℕ → F
  | 0 => perm0 P rp * D
  | 1 => perm1 P * D
  | 2 => perm2 P * D
  | 3 => lookup3 P rp * D
  | 4 => lookup4 P rp
  | 5 => lookup5 P * D
  | 6 => arith6 P * P 21 * D
  | 7 => arith7 P * P 21 * D
  | 8 => rangeCheck (P 29 - P 28) * (P 22 * D)
  | 9 => rangeCheck (P 30 - P 29) * (P 22 * D)
  | 10 => rangeCheck (P 31 - P 30) * (P 22 * D)
  | 11 => rangeCheck (P 36 - P 31) * (P 22 * D)
  | 12 => ell12 P * (P 23 * D)
  | 13 => ell13 P * (P 23 * D)
  | 14 => mem14 P rp.eta * (P 24 * D)
  | 15 => mem15 P * (P 24 * D)
  | 16 => mem16 P * (P 24 * D)
  | 17 => mem17 P rp.eta * (P 24 * D)
  | 18 => mem18 P * (P 24 * D)
  | 19 => mem19 P rp.eta * (P 24 * D)
  | 20 => rom20 P rp * (P 24 * D)
  | 21 => rom21 P * P 24
  | 22 => nnf22 P * (P 25 * D)
  | 23 => ext P 0 * (P 26 * D)
  | 24 => ext P 1 * (P 26 * D)
  | 25 => ext P 2 * (P 26 * D)
  | 26 => ext P 3 * (P 26 * D)
  | 27 => int P 0 * (P 27 * D)
  | 28 => int P 1 * (P 27 * D)
  | 29 => int P 2 * (P 27 * D)
  | _ => int P 3 * (P 27 * D)

/-- develop's batched sum: slot 0, plus slot `k + 1` times `A k` for every `k < 30`. -/
def devSum (P : ℕ → F) (rp : Params) (A : ℕ → F) (D : F) : F :=
  slot P rp D 0 + ∑ k ∈ Finset.range 30, slot P rp D (k + 1) * A k

end Rel
