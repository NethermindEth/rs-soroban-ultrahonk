import FieldProof.TranscriptReader
/-! The core's `negate` of a G1 point equals develop's, for every 64 bytes and every host. Both
write `p - y mod 2^256` over a nonzero `y` and keep the other bytes, so no bound on `y` is
needed. -/
set_option exponentiation.threshold 600
open Aeneas Aeneas.Std Result field_proof WP

namespace Negate

open Library (U4 u256_lt sbb_spec mask_zero bit_zero bit_cases words_of_u256)
open Consistency.Core (beNum)
open Tx (be32)

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ v => P v ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases e : m <;> rw [e] at h <;> simp_all

/-- The BN254 base-field modulus. -/
def p : ℕ := 21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- The number that both sides write for `-y`. -/
def neg (n : ℕ) : ℕ := if n = 0 then 0 else (p + 2^256 - n) % 2^256

/-- The bytes of `-(x || y)`. -/
def negBytes (b : Array U8 64#usize) (y : Array U8 32#usize) : List U8 :=
  b.val.take 32 ++ be32 (neg (beNum y))

/-! ## The core's `negate_y` -/

/-- The number that the last `n` of 32 big-endian bytes hold. -/
def tail (b : Array U8 32#usize) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (b.val[31 - j]!).val * 2^(8*j)

theorem tail_succ (b : Array U8 32#usize) (n : ℕ) :
    tail b (n+1) = tail b n + (b.val[31 - n]!).val * 2^(8*n) := by
  simp [tail, Finset.sum_range_succ]

theorem tail_all (b : Array U8 32#usize) : tail b 32 = beNum b := by
  simp only [tail, Finset.sum_range_succ, Finset.sum_range_zero, beNum, Sumcheck.beWord]
  norm_num
  ring

theorem tail_lt (b : Array U8 32#usize) (n : ℕ) : tail b n < 2^(8*n) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail_succ]
    have h2 : (b.val[31 - n]!).val < 2^8 := by scalar_tac
    have h3 : 2^(8*(n+1)) = 2^8 * 2^(8*n) := by ring
    have h4 : ((b.val[31 - n]!).val + 1) * 2^(8*n) ≤ 2^8 * 2^(8*n) := Nat.mul_le_mul_right _ h2
    rw [h3]; rw [Nat.add_mul] at h4; omega

theorem tail_set (b : Array U8 32#usize) (i : Usize) (x : U8) (n : ℕ) (hn : n + i.val < 32) :
    tail (b.set i x) n = tail b n := by
  unfold tail
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have := Array.getElem!_Nat_set_ne b i (31 - j) x (by omega)
  rw [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this
  rw [this]

theorem modulus_num : beNum ultrahonk_core.point.FP_MODULUS_BE = p := by
  unfold ultrahonk_core.point.FP_MODULUS_BE beNum Sumcheck.beWord
  simp [Array.make, p]

/-- One byte of the subtraction with borrow, on 16-bit words. -/
theorem byte_step (m y b t d : ℕ) (hm : m < 256) (hy : y < 256) (hb : b ≤ 1)
    (ht : t = (m + (65536 - y)) % 65536) (hd : d = (t + (65536 - b)) % 65536) :
    d % 256 + y + b = m + 256 * (d / 256 % 2) := by omega

theorem widen_spec (x : U8) : lift (core.convert.num.FromU16U8.from x) ⦃ z => z.val = x.val ⦄ := by
  simp only [lift, spec_ok]; exact core.convert.num.FromU16U8.from_val_eq x

theorem negate_loop_spec (y : Array U8 32#usize) :
    ultrahonk_core.point.negate_y_loop y y 0#u16 32#usize
      ⦃ out => beNum out = (p + 2^256 - beNum y) % 2^256 ⦄ := by
  unfold ultrahonk_core.point.negate_y_loop
  apply loop.spec_decr_nat (measure := fun s => s.2.2.val)
    (inv := fun (out, b, i) => i.val ≤ 32 ∧ b.val ≤ 1 ∧
      tail out (32 - i.val) + tail y (32 - i.val)
        = tail ultrahonk_core.point.FP_MODULUS_BE (32 - i.val) + b.val * 2^(8*(32 - i.val)))
  · rintro ⟨out, b, i⟩ ⟨hi, hb, h⟩
    unfold ultrahonk_core.point.negate_y_loop.body
    dsimp only at hi hb h ⊢
    split
    · have hi0 : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨m, hm⟩
      step with widen_spec as ⟨m', em⟩
      step as ⟨v, hv⟩
      step with widen_spec as ⟨v', ev⟩
      step as ⟨t, ht⟩
      step as ⟨d, hd⟩
      step as ⟨o, ho⟩
      step as ⟨a, ha⟩
      step as ⟨s, hs⟩
      step as ⟨b1, hb1⟩
      rw [← getElem!_pos] at hm hv
      have hml : m.val < 256 := by scalar_tac
      have hvl : v.val < 256 := by scalar_tac
      have et : t.val = (m.val + (65536 - v.val)) % 65536 := by
        rw [ht, core.num.U16.wrapping_sub_val_eq, em, ev]; simp [U16.size, U16.numBits]
      have ed : d.val = (t.val + (65536 - b.val)) % 65536 := by
        rw [hd, core.num.U16.wrapping_sub_val_eq]; simp [U16.size, U16.numBits]
      have eo : o.val = d.val % 256 := by rw [ho, UScalar.cast_val_eq]; simp
      have eb : b1.val = d.val / 256 % 2 := by
        rw [hb1, UScalar.val_and, hs, Nat.shiftRight_eq_div_pow]
        exact Nat.and_one_is_mod _
      have key := byte_step _ _ _ _ _ hml hvl hb et ed
      rw [← eo, ← eb] at key
      have en : 32 - i1.val = (32 - i.val) + 1 := by omega
      have ei : 31 - (32 - i.val) = i1.val := by omega
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ha, en, tail_succ, tail_succ, tail_succ, ei, tail_set _ _ _ _ (by omega), ← hm, ← hv]
      have es : (out.set i1 o).val[i1.val]! = o := by simp_lists
      rw [es, show 2^(8*(32 - i.val + 1)) = 256 * 2^(8*(32 - i.val)) by ring]
      linear_combination h + 2^(8*(32 - i.val)) * key
    · have h0 : i.val = 0 := by scalar_tac
      simp only [spec_ok]
      rw [h0, Nat.sub_zero, tail_all, tail_all, tail_all, modulus_num] at h
      have hl := tail_lt out 32
      have hy := tail_lt y 32
      rw [tail_all] at hl hy
      unfold p at h ⊢
      norm_num at h hl hy ⊢
      omega
  · simp [tail]

/-- The library's comparison of two lists of bytes. -/
theorem allM_eq (l : List (U8 × U8)) :
    List.allM (fun (x, y) => do let b ← core.cmp.PartialEqU8.ne x y; ok (¬ b)) l
      ⦃ b => b = true ↔ ∀ q ∈ l, q.1 = q.2 ⦄ := by
  induction l with
  | nil => simp [List.allM, pure]
  | cons q l ih =>
    obtain ⟨x, y⟩ := q
    by_cases h : x = y
    · simpa [List.allM, core.cmp.PartialEqU8, h] using ih
    · simp [List.allM, h, pure]

theorem is_zero_spec (y : Array U8 32#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 y (Array.repeat 32#usize 0#u8)
      ⦃ b => b = true ↔ beNum y = 0 ⦄ := by
  unfold core.array.equality.PartialEqArray.eq
  rw [ite_eq_left (by simp [Array.length])]
  rw [show (Array.repeat 32#usize 0#u8).val = List.replicate 32 0#u8 from rfl]
  apply spec_mono (allM_eq _)
  intro b hb
  rw [hb]
  have hl : y.val.length = 32 := by simp
  constructor
  · intro h
    have hz : ∀ j < 32, y.val[j]! = 0#u8 := fun j hj => by
      have hm : (y.val[j]!, 0#u8) ∈ List.zip y.val (List.replicate 32 0#u8) := by
        rw [List.mem_iff_getElem]
        refine ⟨j, by rw [List.length_zip, hl, List.length_replicate]; omega, ?_⟩
        rw [getElem!_pos y.val j (by omega), List.getElem_zip, List.getElem_replicate]
      exact h _ hm
    rw [← tail_all]
    exact Finset.sum_eq_zero fun j _ => by rw [hz (31 - j) (by omega)]; simp
  · rintro h ⟨a, c⟩ hq
    rw [← tail_all] at h
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hq
    have hj32 : j < 32 := by rw [List.length_zip, hl] at hj; omega
    simp only [List.getElem_zip, Prod.mk.injEq, List.getElem_replicate] at e
    have h0 := Finset.sum_eq_zero_iff.mp h (31 - j) (Finset.mem_range.mpr (by omega))
    have h1 : (y.val[j]!).val = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h0 | h0
      · rwa [show 31 - (31 - j) = j by omega] at h0
      · exact absurd h0 (by positivity)
    rw [getElem!_pos y.val j (by omega), e.1] at h1
    dsimp only
    rw [← e.2]
    exact UScalar.eq_of_val_eq (by rw [h1]; simp)

theorem negate_y_spec (y : Array U8 32#usize) :
    ultrahonk_core.point.negate_y y ⦃ out => out.val = be32 (neg (beNum y)) ⦄ := by
  apply spec_mono (P₀ := fun out => beNum out = neg (beNum y))
  · unfold ultrahonk_core.point.negate_y neg
    dsimp only
    step with is_zero_spec y as ⟨b, hb⟩
    split
    · rename_i h; have := hb.mp h; simp [this]
    · rename_i h
      have : beNum y ≠ 0 := fun h' => h (hb.mpr h')
      simp only [this, ↓reduceIte]
      exact negate_loop_spec y
  · intro out h; rw [← h, Tx.be32_beNum]

/-- The core's `negate` hands `negBytes` of the point's bytes to the host. -/
theorem core_negate {H S P : Type} (inst : ultrahonk_core.host.Host H S P) (h : H) (pt : P)
    (b : Array U8 64#usize) (hb : inst.point_bytes h pt = ok b) (y : Array U8 32#usize)
    (hy : y.val = b.val.drop 32) (q : Array U8 64#usize) (hq : q.val = negBytes b y) :
    ultrahonk_core.verify.negate inst h pt = inst.point_from_bytes h q := by
  have hl : b.val.length = 64 := by simp
  unfold ultrahonk_core.verify.negate
  rw [hb, bind_ok]
  simp only [lift, bind_ok, Array.to_slice_mut, Array.index_SliceIndexRangeFromUsizeSlice]
  obtain ⟨s1, e1, h1, l1⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 32#usize }
      b.to_slice (by simp))
  rw [e1, uncurry_apply_pair, bind_ok]
  obtain ⟨s2, e2, h2⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 (Array.repeat 32#usize 0#u8).to_slice s1 (by rw [l1]; simp))
  rw [e2, bind_ok]
  obtain ⟨⟨s3, back⟩, e3, h3, l3, hback⟩ := ok_of_spec
    (Array.index_mut_SliceIndexRangeFromUsizeSlice b { start := 32#usize } (by simp))
  rw [e3, bind_ok, uncurry_apply_pair]
  have ey : Array.from_slice (Array.repeat 32#usize 0#u8) s2 = y := by
    apply Aeneas.Std.Array.ext
    rw [Array.from_slice_val _ _ (by rw [h2, h1]; simp), h2, h1, hy]
    simp
  rw [ey]
  obtain ⟨a, e4, h4⟩ := ok_of_spec (negate_y_spec y)
  rw [e4, bind_ok]
  obtain ⟨s5, e5, h5⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s3 a.to_slice (by rw [l3]; simp))
  rw [e5, bind_ok]
  congr 1
  apply Aeneas.Std.Array.ext
  rw [hback, h5, hq, negBytes, ← h4, Array.val_to_slice]
  apply List.ext_getElem (by simp)
  intro k hk hk'
  have hk64 : k < 64 := by simpa using hk
  have hla : a.val.length = 32 := by simp
  rw [← getElem!_pos _ k hk]
  by_cases h : k < 32
  · rw [List.getElem!_setSlice!_prefix _ _ _ _ (by simpa using h),
      List.getElem_append_left (by simp; omega), List.getElem_take, getElem!_pos b.val k (by omega)]
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega),
      List.getElem_append_right (by simp; omega), getElem!_pos a.val _ (by simp; omega)]
    simp [hl]

/-! ## Develop's `negate` -/

theorem P_spec : reference_shplemini.P ⦃ m => u256 m = p ⦄ := by
  unfold reference_shplemini.P
  apply spec_mono (Library.from_words_spec _)
  intro z hz
  rw [words_of_u256, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
  simp [Library.W, p, Array.make]

theorem wrapping_sub_spec (x y : U4) :
    crypto_bigint.uint.sub.Uint.wrapping_sub x y
      ⦃ z => u256 z = (u256 x + 2^256 - u256 y) % 2^256 ⦄ := by
  unfold crypto_bigint.uint.sub.Uint.wrapping_sub crypto_bigint.limb.Limb.ZERO
  step with sbb_spec x y 0#u64 mask_zero as ⟨z, d, hd, h⟩
  rw [bit_zero] at h
  have := u256_lt z
  have := u256_lt x
  have := u256_lt y
  rcases bit_cases hd with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> omega

theorem set_get {n : Usize} (a : Array U8 n) (i : Usize) (x : U8) (k : ℕ) (hi : i.val < n.val) :
    (a.set i x).val[k]! = if k = i.val then x else a.val[k]! := by
  split
  · rename_i e; rw [e]; simp_lists
  · have := Array.getElem!_Nat_set_ne a i k x (by omega)
    rwa [Array.getElem!_Nat_eq, Array.getElem!_Nat_eq] at this

/-- The first loop reads `y`. -/
theorem read_y_spec (b : Array U8 64#usize) :
    reference_shplemini.negate_loop0 b (Array.repeat 32#usize 0#u8) 0#usize
      ⦃ y => y.val = b.val.drop 32 ⦄ := by
  unfold reference_shplemini.negate_loop0
  apply spec_mono (P₀ := fun y : Array U8 32#usize => ∀ k < 32, y.val[k]! = b.val[32 + k]!)
  · apply loop.spec_decr_nat (measure := fun s => 32 - s.2.val)
      (inv := fun (y, i) => i.val ≤ 32 ∧ ∀ k < i.val, y.val[k]! = b.val[32 + k]!)
    · rintro ⟨y, i⟩ ⟨hi, hy⟩
      unfold reference_shplemini.negate_loop0.body
      dsimp only at hi hy ⊢
      split
      · have hi32 : i.val < 32 := by scalar_tac
        step as ⟨i1, hi1⟩
        step as ⟨v, hv⟩
        step as ⟨a, ha⟩
        step as ⟨i3, hi3⟩
        rw [← getElem!_pos] at hv
        refine ⟨by omega, fun k hk => ?_, by omega⟩
        rw [ha, set_get _ _ _ _ (by simpa using hi32)]
        split
        · rename_i e; rw [hv, e]; congr 1
        · exact hy k (by omega)
      · have : i.val = 32 := by scalar_tac
        simp only [spec_ok]
        rwa [this] at hy
    · simp
  · intro y hy
    apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk : k < 32 := by simpa using h1
    rw [List.getElem_drop, ← getElem!_pos y.val k h1,
      ← getElem!_pos b.val (32 + k) (by simp; omega)]
    exact hy k hk

/-- The second loop writes `-y`. -/
theorem write_y_spec (n : Array U8 32#usize) (b : Array U8 64#usize) :
    reference_shplemini.negate_loop1 n b 0#usize ⦃ q => q.val = b.val.take 32 ++ n.val ⦄ := by
  unfold reference_shplemini.negate_loop1
  apply spec_mono (P₀ := fun q : Array U8 64#usize =>
    (∀ k < 32, q.val[k]! = b.val[k]!) ∧ ∀ k < 32, q.val[32 + k]! = n.val[k]!)
  · apply loop.spec_decr_nat (measure := fun s => 32 - s.2.val)
      (inv := fun (q, j) => j.val ≤ 32 ∧ (∀ k < 32, q.val[k]! = b.val[k]!) ∧
        ∀ k < j.val, q.val[32 + k]! = n.val[k]!)
    · rintro ⟨q, j⟩ ⟨hj, h1, h2⟩
      unfold reference_shplemini.negate_loop1.body
      dsimp only at hj h1 h2 ⊢
      split
      · have hj32 : j.val < 32 := by scalar_tac
        step as ⟨v, hv⟩
        step as ⟨i1, hi1⟩
        step as ⟨a, ha⟩
        step as ⟨j1, hj1⟩
        rw [← getElem!_pos] at hv
        have hi64 : i1.val < (64#usize : Usize).val := by simp; omega
        refine ⟨by omega, fun k hk => ?_, fun k hk => ?_, by omega⟩
        · rw [ha, set_get _ _ _ _ hi64, ite_eq_right (by omega)]; exact h1 k hk
        · rw [ha, set_get _ _ _ _ hi64]
          split
          · rw [hv]; congr 1; omega
          · exact h2 k (by omega)
      · have : j.val = 32 := by scalar_tac
        simp only [spec_ok]
        rw [this] at h2; exact ⟨h1, h2⟩
    · simp
  · rintro q ⟨h1, h2⟩
    apply List.ext_getElem (by simp)
    intro k hk hk'
    have hk64 : k < 64 := by simpa using hk
    rw [← getElem!_pos q.val k hk]
    by_cases h : k < 32
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take, h1 k h,
        getElem!_pos b.val k (by simp; omega)]
    · rw [List.getElem_append_right (by simp; omega)]
      have := h2 (k - 32) (by omega)
      rw [show 32 + (k - 32) = k by omega] at this
      rw [this, getElem!_pos n.val (k - 32) (by simp; omega)]
      simp

theorem reference_negate (b : Array U8 64#usize) :
    ∃ y q : _, y.val = b.val.drop 32 ∧ q.val = negBytes b y ∧
      reference_shplemini.negate b = ok q := by
  obtain ⟨y, e, hy⟩ := ok_of_spec (read_y_spec b)
  have H : reference_shplemini.negate b ⦃ q => q.val = negBytes b y ⦄ := by
    unfold reference_shplemini.negate negBytes neg
    dsimp only
    rw [e, bind_ok]
    step with Tx.be_number_spec y as ⟨n, hn⟩
    unfold reference_sumcheck.is_zero
    step with Claims.zero_spec as ⟨z, hz⟩
    step with Library.same_spec n z as ⟨c, hc⟩
    rw [hn, hz] at hc
    split
    · rename_i h
      have h0 := hc.mp h
      have := Tx.be32_beNum y
      rw [h0] at this
      simp only [spec_ok, h0, ↓reduceIte, this, hy, List.take_append_drop]
    · rename_i h
      have h0 : beNum y ≠ 0 := fun h' => h (hc.mpr h')
      step with P_spec as ⟨m, hm⟩
      step with wrapping_sub_spec m n as ⟨d, hd⟩
      step with Tx.encode_spec d as ⟨w, hw⟩
      apply spec_mono (write_y_spec w b)
      intro q hq
      rw [hq, hw, hd, hm, hn]
      simp only [h0, ↓reduceIte]
  obtain ⟨q, e', hq⟩ := ok_of_spec H
  exact ⟨y, q, hy, hq, e'⟩

/-! ## Both together -/

/-- Develop's `negate` never fails, and the core's hands the same bytes to the host. -/
theorem negate_eq {H S P : Type} (inst : ultrahonk_core.host.Host H S P) (h : H) (pt : P)
    (b : Array U8 64#usize) (hb : inst.point_bytes h pt = ok b) :
    ∃ q, reference_shplemini.negate b = ok q ∧
      ultrahonk_core.verify.negate inst h pt = inst.point_from_bytes h q := by
  obtain ⟨y, q, hy, hq, e⟩ := reference_negate b
  exact ⟨q, e, core_negate inst h pt b hb y hy q hq⟩

/-- With the recording host, both return the same point. -/
theorem negate_log (h : host_log.HostLog) (pt : Array U8 64#usize) :
    ∃ q, reference_shplemini.negate pt = ok q ∧ ultrahonk_core.verify.negate
      host_log.HostLog.Insts.Ultrahonk_coreHostHostArrayU644Bytes64 h pt = ok q :=
  negate_eq _ h pt pt rfl

end Negate
