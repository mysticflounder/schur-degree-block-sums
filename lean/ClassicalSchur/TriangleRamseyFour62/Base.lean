/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.Clebsch16
public import ClassicalSchur.TriangleRamseyFour62.Checker

@[expose] public section

/-!
# Soundness of the kernel checker for bounded 4-colouring models around a Clebsch neighbourhood

The checker is defined in `ClassicalSchur.TriangleRamseyFour62.Checker`, which imports only core
Lean: the O(1) register-backed bitmask vectors (`Vec4`, `Vec16`, `Vec32`), the 16-vertex Clebsch
embedding oracle `canEmbed16`, the template colouring `tmplCol`, the 4-colour candidate domain
`Dom4`, the model description `ModelSpec`, the explicit contradiction/propagation tree `HTree`
and its kernel-evaluatable Boolean verifiers `checkHTree` and `checkModelList`. This module
proves the completeness theorem `canEmbed16_complete`, `tmplCol_spec`, and the soundness
theorems `checkHTree_sound` and `checkModelList_sound`.

This module states no bound on `R_4(3)`. The kernel-checked proof of `R_4(3) ≤ 62` (the
bound of Fettes, Kramer and Radziszowski) in `ClassicalSchur.TriangleRamseyFour62` uses this
checker. `ClassicalSchur.ClebschToeplitzSpan` uses the vectors and `tmplCol` through this module.
-/

namespace ClassicalSchur.TriangleRamseyFour62

open Finset
open ClassicalSchur.Clebsch16

namespace Vec4

/-- Every entry of `replicate x` is `x`. -/
theorem get_replicate (x : α) (i : ℕ) : (replicate x).get i = x := by
  rcases i with _ | _ | _ | _ <;> rfl

/-- Reading entry `i < 4` after writing `x` there gives `x`. -/
theorem get_set_same (v : Vec4 α) {i : ℕ} (hi : i < 4) (x : α) :
    (v.set i x).get i = x := by
  cases v; interval_cases i <;> rfl

/-- Writing entry `i < 4` leaves every other entry `j < 4` unchanged. -/
theorem get_set_ne (v : Vec4 α) {i j : ℕ} (hi : i < 4) (hj : j < 4) (hne : j ≠ i) (x : α) :
    (v.set i x).get j = v.get j := by
  cases v; interval_cases i <;> interval_cases j <;> first | contradiction | rfl

end Vec4

namespace Vec16

/-- Every entry of `replicate x` is `x`. -/
theorem get_replicate (x : α) (i : ℕ) : (replicate x).get i = x := by
  simp only [replicate, get, Vec4.get_replicate]

/-- Reading entry `i < 16` after writing `x` there gives `x`. -/
theorem get_set_same (v : Vec16 α) {i : ℕ} (hi : i < 16) (x : α) :
    (v.set i x).get i = x := by
  cases v
  simp only [get, set]
  rw [Vec4.get_set_same _ (by omega), Vec4.get_set_same _ (by omega)]

/-- Writing entry `i < 16` leaves every other entry `j < 16` unchanged. -/
theorem get_set_ne (v : Vec16 α) {i j : ℕ} (hi : i < 16) (hj : j < 16) (hne : j ≠ i) (x : α) :
    (v.set i x).get j = v.get j := by
  cases v
  simp only [get, set]
  by_cases hq : j / 4 = i / 4
  · rw [hq, Vec4.get_set_same _ (by omega), Vec4.get_set_ne _ (by omega) (by omega) (by omega)]
  · rw [Vec4.get_set_ne _ (by omega) (by omega) hq]

end Vec16

namespace Vec32

/-- Every entry of `replicate x` is `x`. -/
theorem get_replicate (x : α) (i : ℕ) : (replicate x).get i = x := by
  unfold get replicate
  cases Nat.ble i 15 <;> simp [Vec16.get_replicate]

/-- Reading entry `i < 32` after writing `x` there gives `x`. -/
theorem get_set_same (v : Vec32 α) {i : ℕ} (hi : i < 32) (x : α) :
    (v.set i x).get i = x := by
  cases v; unfold get set
  cases h : Nat.ble i 15
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi16 : ¬ i ≤ 15 := by rw [← Nat.ble_eq, h]; decide
    exact Vec16.get_set_same _ (by omega) x
  · simp only [↓reduceIte]
    rw [Nat.ble_eq] at h
    exact Vec16.get_set_same _ (by omega) x

/-- Writing entry `i < 32` leaves every other entry `j < 32` unchanged. -/
theorem get_set_ne (v : Vec32 α) {i j : ℕ} (hi : i < 32) (hj : j < 32) (hne : j ≠ i) (x : α) :
    (v.set i x).get j = v.get j := by
  cases v; unfold get set
  cases h1 : Nat.ble i 15 <;> cases h2 : Nat.ble j 15
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hi16 : ¬ i ≤ 15 := by rw [← Nat.ble_eq, h1]; decide
    have hj16 : ¬ j ≤ 15 := by rw [← Nat.ble_eq, h2]; decide
    exact Vec16.get_set_ne _ (by omega) (by omega) (by omega) x
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte]
    rw [Nat.ble_eq] at h1 h2
    exact Vec16.get_set_ne _ (by omega) (by omega) hne x

end Vec32

/-- `kTestBit m k` is `m.testBit k`. -/
@[simp] theorem kTestBit_eq (m k : ℕ) : kTestBit m k = m.testBit k := (rfl)

/-- `kShl m k` is `m <<< k`. -/
@[simp] theorem kShl_eq (m k : ℕ) : kShl m k = m <<< k := (rfl)

/-- `kShr m k` is `m >>> k`. -/
@[simp] theorem kShr_eq (m k : ℕ) : kShr m k = m >>> k := (rfl)

private theorem testBit_add_two_pow_mul {k lo hi : ℕ} (hlo : lo < 2 ^ k) (j : ℕ) :
    (lo + 2 ^ k * hi).testBit j = (if j < k then lo.testBit j else hi.testBit (j - k)) := by
  rw [Nat.add_comm]
  exact Nat.testBit_two_pow_mul_add hi hlo j

private theorem testBit_mod_two_pow (m k j : ℕ) (hj : j < k) :
    (m % 2 ^ k).testBit j = m.testBit j := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true hj, Bool.and_true]

private theorem testBit_div_two_pow (m k j : ℕ) :
    (m / 2 ^ k).testBit j = m.testBit (k + j) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

/-- `kAnd a b` is `a &&& b`. -/
@[simp] theorem kAnd_eq (a b : ℕ) : kAnd a b = a &&& b := (rfl)

/-- `kOr a b` is `a ||| b`. -/
@[simp] theorem kOr_eq (a b : ℕ) : kOr a b = a ||| b := (rfl)

/-- Every bit position `j < 32` of `mask32` is set. -/
theorem testBit_mask32 {j : ℕ} (hj : j < 32) : mask32.testBit j = true := by
  have hm : mask32 = 2 ^ 32 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

/-- Every bit position `j < 16` of `mask16` is set. -/
theorem testBit_mask16 {j : ℕ} (hj : j < 16) : mask16.testBit j = true := by
  have hm : mask16 = 2 ^ 16 - 1 := by decide
  rw [hm, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

private theorem compl8_fin_spec :
    ∀ b : Fin 256,
      255 - b.val < 256 ∧
      ∀ i : Fin 8, (255 - b.val).testBit i.val = !b.val.testBit i.val := by
  decide +kernel

private theorem testBit_compl16_lt {x : ℕ} (hx : x < 65536) {j : ℕ} (hj : j < 16) :
    (65535 - x).testBit j = !x.testBit j := by
  have hlo : x % 256 < 256 := Nat.mod_lt x (by decide)
  have hhi : x / 256 < 256 := by omega
  have hsplit : 65535 - x = (255 - x % 256) + 2 ^ 8 * (255 - x / 256) := by omega
  rw [hsplit, testBit_add_two_pow_mul (show 255 - x % 256 < 2 ^ 8 by omega)]
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte]
    rw [(compl8_fin_spec ⟨x % 256, hlo⟩).2 ⟨j, hj8⟩]
    dsimp only
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, testBit_mod_two_pow x 8 j hj8]
  · simp only [hj8, ↓reduceIte]
    have hj8' : j - 8 < 8 := by omega
    rw [(compl8_fin_spec ⟨x / 256, hhi⟩).2 ⟨j - 8, hj8'⟩]
    dsimp only
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, testBit_div_two_pow, show 8 + (j - 8) = j by omega]

private theorem testBit_compl32_lt {x : ℕ} (hx : x < 4294967296) {j : ℕ} (hj : j < 32) :
    (0xFFFFFFFF - x).testBit j = !x.testBit j := by
  have hlo : x % 65536 < 65536 := Nat.mod_lt x (by decide)
  have hhi : x / 65536 < 65536 := by omega
  have hsplit : 0xFFFFFFFF - x = (65535 - x % 65536) + 2 ^ 16 * (65535 - x / 65536) := by omega
  rw [hsplit, testBit_add_two_pow_mul (show 65535 - x % 65536 < 2 ^ 16 by omega)]
  by_cases hj16 : j < 16
  · simp only [hj16, ↓reduceIte]
    rw [testBit_compl16_lt hlo hj16,
        show (65536 : ℕ) = 2 ^ 16 from rfl, testBit_mod_two_pow x 16 j hj16]
  · simp only [hj16, ↓reduceIte]
    have hj16' : j - 16 < 16 := by omega
    rw [testBit_compl16_lt hhi hj16',
        show (65536 : ℕ) = 2 ^ 16 from rfl, testBit_div_two_pow, show 16 + (j - 16) = j by omega]

/-- For `j < 16`, bit `j` of `compl16 m` is the negation of bit `j` of `m`. -/
theorem testBit_compl16 (m : ℕ) {j : ℕ} (hj : j < 16) :
    (compl16 m).testBit j = !m.testBit j := by
  unfold compl16
  rw [testBit_compl16_lt (Nat.mod_lt m (by decide)) hj,
      show (65536 : ℕ) = 2 ^ 16 from rfl, testBit_mod_two_pow m 16 j hj]

/-- For `j < 32`, bit `j` of `compl32 m` is the negation of bit `j` of `m`. -/
theorem testBit_compl32 (m : ℕ) {j : ℕ} (hj : j < 32) :
    (compl32 m).testBit j = !m.testBit j := by
  unfold compl32
  rw [testBit_compl32_lt (Nat.mod_lt m (by decide)) hj,
      show (4294967296 : ℕ) = 2 ^ 32 from rfl, testBit_mod_two_pow m 32 j hj]

/-- For `j < 32`, bit `j` of `clearMask32 m rem` is `m.testBit j && !rem.testBit j`. -/
theorem testBit_clearMask32 (m rem : ℕ) {j : ℕ} (hj : j < 32) :
    (clearMask32 m rem).testBit j = (m.testBit j && !rem.testBit j) := by
  simp only [clearMask32, kAnd_eq, Nat.testBit_and, testBit_compl32 rem hj]

/-- Bit `j` of `(1 <<< V) - 1 = 2 ^ V - 1` is `decide (j < V)`. -/
theorem testBit_vMask {V j : ℕ} : ((1 <<< V) - 1).testBit j = decide (j < V) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

private theorem pop8_fin_eq :
    ∀ b : Fin 256, pop8 b.val = ((range 8).filter fun i => b.val.testBit i).card := by
  decide +kernel

private theorem pop8_slice_eq (m off : ℕ) :
    pop8 ((m / 2 ^ off) % 256) =
      ((Ico off (off + 8)).filter fun j => m.testBit j).card := by
  have h8 := pop8_fin_eq ⟨(m / 2 ^ off) % 256, Nat.mod_lt _ (by decide)⟩
  dsimp only at h8
  rw [h8]
  refine card_bij (fun i _ => off + i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hir, hbit⟩ := mem_filter.mp hi
    rw [mem_range] at hir
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, testBit_mod_two_pow _ 8 i hir,
        testBit_div_two_pow] at hbit
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hbit⟩
  · intro i1 _ i2 _ h; omega
  · intro j hj
    obtain ⟨hjI, hbit⟩ := mem_filter.mp hj
    rw [mem_Ico] at hjI
    refine ⟨j - off, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, testBit_mod_two_pow _ 8 (j - off) (by omega),
        testBit_div_two_pow, show off + (j - off) = j by omega]
    exact hbit

/-- `pop32 m` is the number of positions `j < 32` with `m.testBit j`. -/
theorem pop32_eq_card_range32 (m : ℕ) :
    pop32 m = ((range 32).filter fun j => m.testBit j).card := by
  unfold pop32
  rw [withNat_eq]
  have h0 : m % 256 = (m / 2 ^ 0) % 256 := by simp
  have h8 : (m / 256) % 256 = (m / 2 ^ 8) % 256 := rfl
  have h16 : (m / 65536) % 256 = (m / 2 ^ 16) % 256 := rfl
  have h24 : (m / 16777216) % 256 = (m / 2 ^ 24) % 256 := rfl
  rw [h0, h8, h16, h24, pop8_slice_eq m 0, pop8_slice_eq m 8,
      pop8_slice_eq m 16, pop8_slice_eq m 24]
  change ((Ico 0 8).filter fun j => m.testBit j).card +
      ((Ico 8 16).filter fun j => m.testBit j).card +
      ((Ico 16 24).filter fun j => m.testBit j).card +
      ((Ico 24 32).filter fun j => m.testBit j).card = _
  have hd1 : Disjoint (Ico 0 8) (Ico 8 16) := by rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  have hd2 : Disjoint (Ico 0 8 ∪ Ico 8 16) (Ico 16 24) := by
    rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  have hd3 : Disjoint ((Ico 0 8 ∪ Ico 8 16) ∪ Ico 16 24) (Ico 24 32) := by
    rw [disjoint_left]; intro x h1 h2; simp at h1 h2; omega
  have hu : ((Ico 0 8 ∪ Ico 8 16) ∪ Ico 16 24) ∪ Ico 24 32 = range 32 := by
    ext x; simp only [mem_union, mem_Ico, mem_range]; omega
  have hs0 : ((Ico 0 8).filter fun j => m.testBit j).card +
      ((Ico 8 16).filter fun j => m.testBit j).card =
      ((Ico 0 8 ∪ Ico 8 16).filter fun j => m.testBit j).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter hd1), ← filter_union]
  have hs1 : ((Ico 0 8 ∪ Ico 8 16).filter fun j => m.testBit j).card +
      ((Ico 16 24).filter fun j => m.testBit j).card =
      (((Ico 0 8 ∪ Ico 8 16) ∪ Ico 16 24).filter fun j => m.testBit j).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter hd2), ← filter_union]
  have hs2 : (((Ico 0 8 ∪ Ico 8 16) ∪ Ico 16 24).filter fun j => m.testBit j).card +
      ((Ico 24 32).filter fun j => m.testBit j).card =
      ((range 32).filter fun j => m.testBit j).card := by
    rw [← hu, ← card_union_of_disjoint (disjoint_filter_filter hd3), ← filter_union]
  omega

/-- If `V ≤ 32` and bits `V` to `31` of `m` are clear, then `pop32 m` is the number of positions
`j < V` with `m.testBit j`. -/
theorem pop32_eq_card_of_high_clear {V : ℕ} (hV : V ≤ 32) (m : ℕ)
    (hhigh : ∀ j : ℕ, V ≤ j → j < 32 → m.testBit j = false) :
    pop32 m = ((range V).filter fun j => m.testBit j).card := by
  rw [pop32_eq_card_range32]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hj32, hbit⟩
    refine ⟨?_, hbit⟩
    by_contra hge
    have hf := hhigh j (by omega) hj32
    rw [hf] at hbit; contradiction
  · rintro ⟨hjV, hbit⟩
    exact ⟨by omega, hbit⟩

private theorem bne_zero_of_testBit {x k : ℕ} (h : x.testBit k = true) : (x != 0) = true := by
  apply bne_iff_ne.mpr
  intro h0; subst h0; simp at h

/-- If bit `t < 16` of `cm` is set and `body t = true`, then `anyBit16 cm body = true`. -/
theorem anyBit16_true_of_testBit (cm : ℕ) (body : ℕ → Bool) {t : ℕ} (ht : t < 16)
    (hbit : cm.testBit t = true) (hbody : body t = true) :
    anyBit16 cm body = true := by
  unfold anyBit16
  simp only [withNat_eq, kTestBit_eq, kAnd_eq]
  interval_cases t
  · have hm : (0x000F : ℕ).testBit 0 = true := by decide
    have hnz : (cm &&& 0x000F != 0) = true := bne_zero_of_testBit (k := 0) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x000F : ℕ).testBit 1 = true := by decide
    have hnz : (cm &&& 0x000F != 0) = true := bne_zero_of_testBit (k := 1) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x000F : ℕ).testBit 2 = true := by decide
    have hnz : (cm &&& 0x000F != 0) = true := bne_zero_of_testBit (k := 2) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x000F : ℕ).testBit 3 = true := by decide
    have hnz : (cm &&& 0x000F != 0) = true := bne_zero_of_testBit (k := 3) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x00F0 : ℕ).testBit 4 = true := by decide
    have hnz : (cm &&& 0x00F0 != 0) = true := bne_zero_of_testBit (k := 4) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x00F0 : ℕ).testBit 5 = true := by decide
    have hnz : (cm &&& 0x00F0 != 0) = true := bne_zero_of_testBit (k := 5) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x00F0 : ℕ).testBit 6 = true := by decide
    have hnz : (cm &&& 0x00F0 != 0) = true := bne_zero_of_testBit (k := 6) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x00F0 : ℕ).testBit 7 = true := by decide
    have hnz : (cm &&& 0x00F0 != 0) = true := bne_zero_of_testBit (k := 7) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x0F00 : ℕ).testBit 8 = true := by decide
    have hnz : (cm &&& 0x0F00 != 0) = true := bne_zero_of_testBit (k := 8) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x0F00 : ℕ).testBit 9 = true := by decide
    have hnz : (cm &&& 0x0F00 != 0) = true := bne_zero_of_testBit (k := 9) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x0F00 : ℕ).testBit 10 = true := by decide
    have hnz : (cm &&& 0x0F00 != 0) = true := bne_zero_of_testBit (k := 10) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0x0F00 : ℕ).testBit 11 = true := by decide
    have hnz : (cm &&& 0x0F00 != 0) = true := bne_zero_of_testBit (k := 11) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0xF000 : ℕ).testBit 12 = true := by decide
    have hnz : (cm &&& 0xF000 != 0) = true := bne_zero_of_testBit (k := 12) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0xF000 : ℕ).testBit 13 = true := by decide
    have hnz : (cm &&& 0xF000 != 0) = true := bne_zero_of_testBit (k := 13) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0xF000 : ℕ).testBit 14 = true := by decide
    have hnz : (cm &&& 0xF000 != 0) = true := bne_zero_of_testBit (k := 14) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]
  · have hm : (0xF000 : ℕ).testBit 15 = true := by decide
    have hnz : (cm &&& 0xF000 != 0) = true := bne_zero_of_testBit (k := 15) (by rw [Nat.testBit_and, hbit, hm]; rfl)
    simp [hnz, hbit, hbody]

private theorem t16Nbr0_spec :
    ∀ t s : Fin 16, (t16Nbr0.get t.val).testBit s.val = (decide (t ≠ s) && decide (clebschT16 t s = 0)) := by
  decide +kernel

private theorem t16Nbr1_spec :
    ∀ t s : Fin 16, (t16Nbr1.get t.val).testBit s.val = (decide (t ≠ s) && decide (clebschT16 t s = 1)) := by
  decide +kernel

private theorem t16Nbr2_spec :
    ∀ t s : Fin 16, (t16Nbr2.get t.val).testBit s.val = (decide (t ≠ s) && decide (clebschT16 t s = 2)) := by
  decide +kernel

private theorem u16Nbr0_spec :
    ∀ t s : Fin 16, (u16Nbr0.get t.val).testBit s.val = (decide (t ≠ s) && decide (clebschU16 t s = 0)) := by
  decide +kernel

private theorem u16Nbr1_spec :
    ∀ t s : Fin 16, (u16Nbr1.get t.val).testBit s.val = (decide (t ≠ s) && decide (clebschU16 t s = 1)) := by
  decide +kernel

private theorem u16Nbr2_spec :
    ∀ t s : Fin 16, (u16Nbr2.get t.val).testBit s.val = (decide (t ≠ s) && decide (clebschU16 t s = 2)) := by
  decide +kernel

private theorem ite_bool_true {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if b then t else e) = t := by
  rw [h]; rfl

private theorem ite_bool_false {α : Sort _} {b : Bool} {t e : α} (h : ¬ (b = true)) :
    (if b then t else e) = e := by
  cases b
  · rfl
  · exact (h rfl).elim

private theorem matchNbrMask_testBit (isU : Bool) (t s : Fin 16) (hne : t ≠ s) (al : ℕ)
    (hal : al.testBit ((if isU then clebschU16 else clebschT16) t s).val = true) :
    (matchNbrMask
      (if isU then u16Nbr0 else t16Nbr0)
      (if isU then u16Nbr1 else t16Nbr1)
      (if isU then u16Nbr2 else t16Nbr2) t.val al).testBit s.val = true := by
  unfold matchNbrMask
  simp only [withNat_eq, kAnd_eq, kOr_eq, Nat.testBit_or]
  cases isU
  · simp only [Bool.false_eq_true, ↓reduceIte] at hal ⊢
    generalize hc : clebschT16 t s = c at hal
    fin_cases c
    · have hm : (1 : ℕ).testBit 0 = true := by decide
      have h1 : (al &&& 1 != 0) = true := bne_zero_of_testBit (k := 0) (by rw [Nat.testBit_and, hal, hm]; rfl)
      have h2 : (t16Nbr0.get t.val).testBit s.val = true := by
        rw [t16Nbr0_spec]; simp [hne, hc]
      rw [ite_bool_true h1, h2]; simp
    · have hm : (2 : ℕ).testBit 1 = true := by decide
      have h1 : (al &&& 2 != 0) = true := bne_zero_of_testBit (k := 1) (by rw [Nat.testBit_and, hal, hm]; rfl)
      have h2 : (t16Nbr1.get t.val).testBit s.val = true := by
        rw [t16Nbr1_spec]; simp [hne, hc]
      rw [ite_bool_true h1, h2]; simp
    · have hm : (4 : ℕ).testBit 2 = true := by decide
      have h1 : (al &&& 4 != 0) = true := bne_zero_of_testBit (k := 2) (by rw [Nat.testBit_and, hal, hm]; rfl)
      have h2 : (t16Nbr2.get t.val).testBit s.val = true := by
        rw [t16Nbr2_spec]; simp [hne, hc]
      rw [ite_bool_true h1, h2]; simp
  · simp only [↓reduceIte] at hal ⊢
    generalize hc : clebschU16 t s = c at hal
    fin_cases c
    · have hm : (1 : ℕ).testBit 0 = true := by decide
      have h1 : (al &&& 1 != 0) = true := bne_zero_of_testBit (k := 0) (by rw [Nat.testBit_and, hal, hm]; rfl)
      have h2 : (u16Nbr0.get t.val).testBit s.val = true := by
        rw [u16Nbr0_spec]; simp [hne, hc]
      rw [ite_bool_true h1, h2]; simp
    · have hm : (2 : ℕ).testBit 1 = true := by decide
      have h1 : (al &&& 2 != 0) = true := bne_zero_of_testBit (k := 1) (by rw [Nat.testBit_and, hal, hm]; rfl)
      have h2 : (u16Nbr1.get t.val).testBit s.val = true := by
        rw [u16Nbr1_spec]; simp [hne, hc]
      rw [ite_bool_true h1, h2]; simp
    · have hm : (4 : ℕ).testBit 2 = true := by decide
      have h1 : (al &&& 4 != 0) = true := bne_zero_of_testBit (k := 2) (by rw [Nat.testBit_and, hal, hm]; rfl)
      have h2 : (u16Nbr2.get t.val).testBit s.val = true := by
        rw [u16Nbr2_spec]; simp [hne, hc]
      rw [ite_bool_true h1, h2]; simp

private theorem hasEmptySubPair_false_of_witness {sz : ℕ} (_hsz : sz ≤ 16) (subMat : Vec16 (Vec16 ℕ))
    (hw : ∀ i j : ℕ, i < j → j < sz → ∃ c : Fin 3, ((subMat.get i).get j).testBit c.val = true) :
    hasEmptySubPair sz subMat = false := by
  unfold hasEmptySubPair
  have hJ : ∀ (i j remJ : ℕ), i < j → j + remJ = sz →
      hasEmptyLoopJ (subMat.get i) j remJ = false := by
    intro i j remJ
    induction remJ generalizing j with
    | zero => intros; rfl
    | succ rJ ih =>
      intro hij hsum
      obtain ⟨c, hc⟩ := hw i j hij (by omega)
      have hnz : ¬ ((subMat.get i).get j == 0) = true := by
        intro h0
        have heq : (subMat.get i).get j = 0 := beq_iff_eq.mp h0
        rw [heq] at hc; simp at hc
      unfold hasEmptyLoopJ
      rw [ite_bool_false hnz]
      exact ih (j + 1) (by omega) (by omega)
  have hI : ∀ (i remI : ℕ), i + remI = sz →
      hasEmptyLoopI sz subMat i remI = false := by
    intro i remI
    induction remI generalizing i with
    | zero => intros; rfl
    | succ rI ih =>
      intro hsum
      unfold hasEmptyLoopI
      have hjf := hJ i (i + 1) (sz - (i + 1)) (by omega) (by omega)
      rw [ite_bool_false (by rw [hjf]; decide)]
      exact ih (i + 1) (by omega)
  exact hI 0 sz (by omega)

private theorem filterFutureCand_complete (isU : Bool) {mk : ℕ} (hmk : mk ≤ 16)
    (φ : Fin mk → Fin 16) (hφ_inj : Function.Injective φ)
    (subRow : Vec16 ℕ) (step : Fin mk) (usedNext : ℕ)
    (hstep_row : ∀ (s : Fin mk), step.val < s.val →
      ((subRow.get s.val).testBit
        ((if isU then clebschU16 else clebschT16) (φ step) (φ s)).val) = true)
    (s2 rem : ℕ) (hsum : s2 + rem = mk) (hle : step.val + 1 ≤ s2)
    (cand : Vec16 ℕ)
    (hunused : ∀ (s : Fin mk), step.val + 1 ≤ s.val → usedNext.testBit (φ s).val = false)
    (hcand : ∀ (s : Fin mk), step.val + 1 ≤ s.val → (cand.get s.val).testBit (φ s).val = true) :
    ∃ nxt : Vec16 ℕ,
      filterFutureCand
        (if isU then u16Nbr0 else t16Nbr0)
        (if isU then u16Nbr1 else t16Nbr1)
        (if isU then u16Nbr2 else t16Nbr2)
        subRow (φ step).val usedNext s2 rem cand = some nxt ∧
      ∀ (s : Fin mk), step.val + 1 ≤ s.val → (nxt.get s.val).testBit (φ s).val = true := by
  induction rem generalizing s2 cand with
  | zero =>
    exact ⟨cand, rfl, hcand⟩
  | succ r ih =>
    unfold filterFutureCand
    simp only [withNat_eq, kAnd_eq]
    let sFin : Fin mk := ⟨s2, by omega⟩
    by_cases hal7 : (subRow.get s2 == 7) = true
    · rw [ite_bool_true hal7]
      exact ih (s2 + 1) (by omega) (by omega) cand hcand
    · rw [ite_bool_false hal7]
      have hne_φ : φ step ≠ φ sFin := fun e => by
        have := congrArg Fin.val (hφ_inj e); dsimp [sFin] at this; omega
      have hmt : (matchNbrMask
          (if isU then u16Nbr0 else t16Nbr0)
          (if isU then u16Nbr1 else t16Nbr1)
          (if isU then u16Nbr2 else t16Nbr2) (φ step).val (subRow.get s2)).testBit
          (φ sFin).val = true :=
        matchNbrMask_testBit isU (φ step) (φ sFin) hne_φ _ (hstep_row sFin (by dsimp [sFin]; omega))
      have hnc_bit : (((cand.get s2) &&& matchNbrMask
          (if isU then u16Nbr0 else t16Nbr0)
          (if isU then u16Nbr1 else t16Nbr1)
          (if isU then u16Nbr2 else t16Nbr2) (φ step).val (subRow.get s2)).testBit
          (φ sFin).val) = true := by
        rw [Nat.testBit_and, hcand sFin hle, hmt]; rfl
      have hcompl : (compl16 usedNext).testBit (φ sFin).val = true := by
        rw [testBit_compl16 _ (φ sFin).isLt, hunused sFin hle]; rfl
      have hnz : ¬ ((((cand.get s2) &&& matchNbrMask
          (if isU then u16Nbr0 else t16Nbr0)
          (if isU then u16Nbr1 else t16Nbr1)
          (if isU then u16Nbr2 else t16Nbr2) (φ step).val (subRow.get s2)) &&&
          compl16 usedNext) == 0) = true := by
        intro h0
        have heq0 := beq_iff_eq.mp h0
        have hb : (0 : ℕ).testBit (φ sFin).val = true := by
          rw [← heq0, Nat.testBit_and, hnc_bit, hcompl]; rfl
        simp at hb
      rw [ite_bool_false hnz]
      apply ih (s2 + 1) (by omega) (by omega)
      intro s hs
      by_cases heq : s.val = s2
      · rw [heq, Vec16.get_set_same _ (by omega)]
        have hs_eq : s = sFin := Fin.ext heq
        rw [hs_eq]; exact hnc_bit
      · rw [Vec16.get_set_ne _ (by omega) (by omega) heq]
        exact hcand s hs

/-- **Completeness of `canEmbed16`**: if a vertex list of size `mk ≤ 16` embeds injectively into
either `clebschT16` or `clebschU16` compatibly with `subMat`, then `canEmbed16 mk subMat = true`. -/
theorem canEmbed16_complete {mk : ℕ} (hmk : mk ≤ 16) (subMat : Vec16 (Vec16 ℕ)) (isU : Bool)
    (φ : Fin mk → Fin 16) (hφ_inj : Function.Injective φ)
    (hcompat : ∀ (i j : Fin mk), i.val < j.val →
      (((subMat.get i.val).get j.val).testBit
        ((if isU then clebschU16 else clebschT16) (φ i) (φ j)).val) = true) :
    canEmbed16 mk subMat = true := by
  unfold canEmbed16
  have hnotgt : ¬ (mk > 16) := by omega
  rw [ite_eq_right hnotgt]
  by_cases hle1 : mk ≤ 1
  · rw [ite_eq_left hle1]
  · rw [ite_eq_right hle1]
    have hemp : hasEmptySubPair mk subMat = false :=
      hasEmptySubPair_false_of_witness hmk subMat fun i j hij hj =>
        ⟨(if isU then clebschU16 else clebschT16) (φ ⟨i, by omega⟩) (φ ⟨j, hj⟩),
          hcompat ⟨i, by omega⟩ ⟨j, hj⟩ hij⟩
    rw [ite_bool_false (by rw [hemp]; decide)]
    by_cases hmk2 : (mk == 2) = true
    · rw [ite_bool_true hmk2]
    · rw [ite_bool_false hmk2]
      have h0lt : 0 < mk := by omega
      obtain ⟨α, hα0, hα_col⟩ : ∃ α : Equiv.Perm (Fin 16),
          α (φ ⟨0, h0lt⟩) = 0 ∧
          ∀ x y : Fin 16, x ≠ y →
            (if isU then clebschU16 else clebschT16) (α x) (α y) =
            (if isU then clebschU16 else clebschT16) x y := by
        cases isU
        · obtain ⟨α, h1, h2⟩ := clebschT16_vertexTransitive (φ ⟨0, h0lt⟩)
          exact ⟨α, h1, h2⟩
        · obtain ⟨α, h1, h2⟩ := clebschU16_vertexTransitive (φ ⟨0, h0lt⟩)
          exact ⟨α, h1, h2⟩
      let φ' : Fin mk → Fin 16 := fun i => α (φ i)
      have hφ'_inj : Function.Injective φ' := α.injective.comp hφ_inj
      have hφ'_0 : φ' ⟨0, h0lt⟩ = 0 := hα0
      have hcompat' : ∀ (i j : Fin mk), i.val < j.val →
          (((subMat.get i.val).get j.val).testBit
            ((if isU then clebschU16 else clebschT16) (φ' i) (φ' j)).val) = true := by
        intro i j hij
        dsimp only [φ']
        have hne_ij : φ i ≠ φ j := hφ_inj.ne (fun e => by rw [e] at hij; omega)
        rw [hα_col (φ i) (φ j) hne_ij]
        exact hcompat i j hij
      suffices hon : canEmbed16On isU mk subMat = true by
        cases isU <;> simp [hon]
      unfold canEmbed16On
      have hbt : ∀ (rem step : ℕ) (used : ℕ) (cand : Vec16 ℕ),
          step + rem = mk →
          (∀ s : Fin mk, step ≤ s.val → used.testBit (φ' s).val = false) →
          (∀ s : Fin mk, step ≤ s.val → (cand.get s.val).testBit (φ' s).val = true) →
          btEmbed
            (if isU then u16Nbr0 else t16Nbr0)
            (if isU then u16Nbr1 else t16Nbr1)
            (if isU then u16Nbr2 else t16Nbr2)
            mk subMat rem step used cand = true := by
        intro rem
        induction rem with
        | zero => intros; rfl
        | succ r ih =>
          intro step used cand hsum hunused hcand
          unfold btEmbed
          simp only [withNat_eq, kAnd_eq, kOr_eq, kShl_eq]
          let stepFin : Fin mk := ⟨step, by omega⟩
          have hcm_bit : (((cand.get step) &&& compl16 used).testBit (φ' stepFin).val) = true := by
            rw [Nat.testBit_and, hcand stepFin le_rfl,
                testBit_compl16 _ (φ' stepFin).isLt, hunused stepFin le_rfl]; rfl
          apply anyBit16_true_of_testBit _ _ (φ' stepFin).isLt hcm_bit
          have hunused_next : ∀ s : Fin mk, step + 1 ≤ s.val →
              (used ||| (1 <<< (φ' stepFin).val)).testBit (φ' s).val = false := by
            intro s hs
            rw [Nat.testBit_or, hunused s (by omega), Bool.false_or,
                Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            apply decide_eq_false
            intro heq
            have := congrArg Fin.val (hφ'_inj (Fin.ext heq))
            dsimp [stepFin] at this; omega
          obtain ⟨nxt, hfilt, hnxt⟩ := filterFutureCand_complete isU hmk φ' hφ'_inj
            (subMat.get step) stepFin (used ||| (1 <<< (φ' stepFin).val))
            (fun s hs => hcompat' stepFin s hs)
            (step + 1) r (by omega) le_rfl cand hunused_next
            (fun s hs => hcand s (by dsimp [stepFin] at hs; omega))
          rw [hfilt]
          dsimp only
          rw [withVec16_eq]
          exact ih (step + 1) _ nxt (by omega) hunused_next hnxt
      apply hbt mk 0 0 ((Vec16.replicate 0xFFFF).set 0 1) (by omega)
      · intro s _; simp
      · intro s _
        by_cases hs0 : s.val = 0
        · have hs_eq : s = ⟨0, h0lt⟩ := Fin.ext hs0
          rw [hs0, Vec16.get_set_same _ (by decide), hs_eq, hφ'_0]; rfl
        · rw [Vec16.get_set_ne _ (by decide) (by omega) hs0, Vec16.get_replicate]
          exact testBit_mask16 (φ' s).isLt

/-! ### Global analytical invariants of a triangle-free 4-colouring of `K_62` -/

/-- A symmetric 4-colouring of the off-diagonal pairs of `Fin 62` with no monochromatic triangle. -/
def SymTriangleFree4 (f : Fin 62 → Fin 62 → Fin 4) : Prop :=
  (∀ x y : Fin 62, f x y = f y x) ∧
  ∀ x y z : Fin 62, x ≠ y → y ≠ z → x ≠ z → ¬ (f x y = f y z ∧ f x y = f x z)

/-- The colour-`q` neighbourhood of `w` in the 4-colouring `f` of `K_62`: the vertices `z ≠ w` with
`f w z = q`. -/
def nbhd4 (f : Fin 62 → Fin 62 → Fin 4) (q : Fin 4) (w : Fin 62) : Finset (Fin 62) :=
  (univ : Finset (Fin 62)).filter fun z => z ≠ w ∧ f w z = q

/-- The colour-`q` degree of `w`: the size of `nbhd4 f q w`. -/
def degCol4 (f : Fin 62 → Fin 62 → Fin 4) (q : Fin 4) (w : Fin 62) : ℕ :=
  (nbhd4 f q w).card

/-- Map colours `c ≠ q` (`Fin 4`) to `Fin 3` in increasing order (`0, 1, 2`), inverse to `q.succAbove`. -/
def compressCol (q c : Fin 4) : Fin 3 :=
  if h : c.val < q.val then ⟨c.val, by have := q.isLt; omega⟩
  else ⟨c.val - 1, by have := c.isLt; omega⟩

private theorem palAt_eq_succAbove :
    ∀ (q : Fin 4) (lc : Fin 3), palAt q.val lc.val = (q.succAbove lc).val := by
  decide

private theorem succAbove_compressCol :
    ∀ (q c : Fin 4), c ≠ q → q.succAbove (compressCol q c) = c := by
  decide

private theorem compressCol_succAbove :
    ∀ (q : Fin 4) (lc : Fin 3), compressCol q (q.succAbove lc) = lc := by
  decide

/-- The four colour degrees of a vertex of `K_62` sum to `61`. -/
theorem sum_degCol4_eq_61 (f : Fin 62 → Fin 62 → Fin 4) (w : Fin 62) :
    degCol4 f 0 w + degCol4 f 1 w + degCol4 f 2 w + degCol4 f 3 w = 61 := by
  have hcard := card_eq_sum_card_fiberwise (f := fun z : Fin 62 => f w z)
    (s := (univ : Finset (Fin 62)).erase w) (t := (univ : Finset (Fin 4)))
    (fun _ _ => mem_univ _)
  rw [card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin] at hcard
  have hfib : ∀ q : Fin 4,
      (((univ : Finset (Fin 62)).erase w).filter fun z => f w z = q) = nbhd4 f q w := by
    intro q; ext z; simp [nbhd4, and_comm]
  have hsum4 : ∑ q ∈ (univ : Finset (Fin 4)),
      (((univ : Finset (Fin 62)).erase w).filter fun z => f w z = q).card =
      degCol4 f 0 w + degCol4 f 1 w + degCol4 f 2 w + degCol4 f 3 w := by
    rw [show (univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp [degCol4, hfib]
    omega
  omega

/-- Induced triangle-free 3-colouring on an enumerated subset of `nbhd4 f q w`. -/
theorem symTriangleFree3_of_nbhd4 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    (q : Fin 4) (w : Fin 62) {m : ℕ} (e : Fin m → Fin 62) (he_inj : Function.Injective e)
    (he_mem : ∀ i : Fin m, e i ∈ nbhd4 f q w) :
    SymTriangleFree3 m (fun i j => compressCol q (f (e i) (e j))) := by
  have hneq_q : ∀ i j : Fin m, i ≠ j → f (e i) (e j) ≠ q := by
    intro i j hij hfq
    obtain ⟨_, h1, hq1⟩ := mem_filter.mp (he_mem i)
    obtain ⟨_, h2, hq2⟩ := mem_filter.mp (he_mem j)
    exact hf.2 w (e i) (e j) h1.symm (he_inj.ne hij) h2.symm
      ⟨hq1.trans hfq.symm, hq1.trans hq2.symm⟩
  refine ⟨fun i j => by dsimp only; rw [hf.1 (e i) (e j)], ?_⟩
  intro i j k hij hjk hik ⟨h1, h2⟩
  have hc1 : f (e i) (e j) = f (e j) (e k) := by
    have h := congrArg q.succAbove h1
    rwa [succAbove_compressCol q _ (hneq_q i j hij),
         succAbove_compressCol q _ (hneq_q j k hjk)] at h
  have hc2 : f (e i) (e j) = f (e i) (e k) := by
    have h := congrArg q.succAbove h2
    rwa [succAbove_compressCol q _ (hneq_q i j hij),
         succAbove_compressCol q _ (hneq_q i k hik)] at h
  exact hf.2 (e i) (e j) (e k) (he_inj.ne hij) (he_inj.ne hjk) (he_inj.ne hik) ⟨hc1, hc2⟩

/-- In a triangle-free 4-colouring of `K_62` every colour degree is at most `16`: the colour-`q`
neighbourhood carries a triangle-free 3-colouring (`symTriangleFree3_of_nbhd4`), in which each
vertex has at most `5` neighbours of each colour (`deg3_le_five`). -/
theorem degCol4_le_16 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    (q : Fin 4) (w : Fin 62) : degCol4 f q w ≤ 16 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq (s := nbhd4 f q w) (n := 17) hgt
  let e : Fin 17 ↪o Fin 62 := S.orderEmbOfFin hS_card
  have hg := symTriangleFree3_of_nbhd4 hf q w e e.injective
    (fun i => hS_sub (orderEmbOfFin_mem S hS_card i))
  have hd0 := deg3_le_five hg 0 0
  have hd1 := deg3_le_five hg 0 1
  have hd2 := deg3_le_five hg 0 2
  have hsum := sum_deg3_eq (fun i j => compressCol q (f (e i) (e j))) 0
  omega

/-- In a triangle-free 4-colouring of `K_62`, a vertex `u` of the colour-`q` neighbourhood of `w`
has, for a colour `c2 ≠ q`, at most `5` neighbours of colour `c2` inside that neighbourhood. -/
theorem subdeg_nbhd4_le_5 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    (q : Fin 4) (w u : Fin 62) (hu : u ∈ nbhd4 f q w) (c2 : Fin 4) (_hc2 : c2 ≠ q) :
    ((nbhd4 f q w).filter fun z => z ≠ u ∧ f u z = c2).card ≤ 5 := by
  let S := nbhd4 f q w
  let e : Fin S.card ↪o Fin 62 := S.orderEmbOfFin rfl
  have hg := symTriangleFree3_of_nbhd4 hf q w e e.injective
    (fun i => orderEmbOfFin_mem S rfl i)
  have hu_range : u ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]; exact mem_coe.mpr hu
  obtain ⟨iu, hiu⟩ := hu_range
  have hd5 := deg3_le_five hg iu (compressCol q c2)
  have hsub : ((nbhd4 f q w).filter fun z => z ≠ u ∧ f u z = c2) ⊆
      ((univ : Finset (Fin S.card)).filter fun j =>
        j ≠ iu ∧ compressCol q (f (e iu) (e j)) = compressCol q c2).image e := by
    intro z hz
    obtain ⟨hzS, hzu, hfz⟩ := mem_filter.mp hz
    have hzr : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact mem_coe.mpr hzS
    obtain ⟨jz, rfl⟩ := hzr
    refine mem_image.mpr ⟨jz, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, rfl⟩
    · intro hji; exact hzu (by rw [hji, hiu])
    · rw [hiu, hfz]
  calc ((nbhd4 f q w).filter fun z => z ≠ u ∧ f u z = c2).card
      ≤ (((univ : Finset (Fin S.card)).filter fun j =>
          j ≠ iu ∧ compressCol q (f (e iu) (e j)) = compressCol q c2).image e).card :=
        card_le_card hsub
    _ = ((univ : Finset (Fin S.card)).filter fun j =>
          j ≠ iu ∧ compressCol q (f (e iu) (e j)) = compressCol q c2).card :=
        card_image_of_injective _ e.injective
    _ ≤ 5 := hd5

private theorem dite_true' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : P) :
    @dite α P inst t e = t h := by
  cases inst with
  | isFalse hn => exact (hn h).elim
  | isTrue _ => rfl

private theorem dite_false' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : ¬ P) :
    @dite α P inst t e = e h := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact (h hp).elim

/-- The colour-`q` neighbourhood of `w` embeds injectively (with fixed `compressCol q` colours)
into `clebschT16` or `clebschU16`. -/
def EmbedsInClebsch16 (f : Fin 62 → Fin 62 → Fin 4) (q : Fin 4) (w : Fin 62) : Prop :=
  ∃ (isU : Bool) (φ : Fin 62 → Fin 16),
    Set.InjOn φ (nbhd4 f q w : Set (Fin 62)) ∧
    ∀ z1 ∈ nbhd4 f q w, ∀ z2 ∈ nbhd4 f q w, z1 ≠ z2 →
      compressCol q (f z1 z2) = (if isU then clebschU16 else clebschT16) (φ z1) (φ z2)

/-- In a triangle-free 4-colouring of `K_62`, a colour-`q` neighbourhood with at least `15` vertices
embeds into `clebschT16` or `clebschU16` (`EmbedsInClebsch16`), by `clebsch15_embeds` for `15`
vertices and `clebsch16_classification` for `16`. -/
theorem embeds_of_degCol4_ge_15 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    (q : Fin 4) (w : Fin 62) (h15 : 15 ≤ degCol4 f q w) :
    EmbedsInClebsch16 f q w := by
  classical
  have h16 := degCol4_le_16 hf q w
  have hcases : (nbhd4 f q w).card = 15 ∨ (nbhd4 f q w).card = 16 := by
    unfold degCol4 at h15 h16; omega
  rcases hcases with hcard | hcard
  · let e : Fin 15 ↪o Fin 62 := (nbhd4 f q w).orderEmbOfFin hcard
    have hg := symTriangleFree3_of_nbhd4 hf q w e e.injective
      (fun i => orderEmbOfFin_mem _ hcard i)
    obtain ⟨ψ, hcol⟩ := clebsch15_embeds hg
    let idxOf : Fin 62 → Fin 15 := fun z =>
      if h : ∃ i : Fin 15, e i = z then Classical.choose h else 0
    have hidx : ∀ z ∈ nbhd4 f q w, e (idxOf z) = z := by
      intro z hz
      have hzr : ∃ i : Fin 15, e i = z := by
        have hr : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact mem_coe.mpr hz
        exact hr
      change e (if h : ∃ i : Fin 15, e i = z then Classical.choose h else 0) = z
      rw [dite_true' hzr]
      exact Classical.choose_spec hzr
    have hinj : Set.InjOn (fun z => ψ (idxOf z)) (nbhd4 f q w : Set (Fin 62)) := by
      intro z1 hz1 z2 hz2 heq
      have hi := ψ.injective heq
      rw [← hidx z1 hz1, ← hidx z2 hz2, hi]
    rcases hcol with hT | hU
    · refine ⟨false, fun z => ψ (idxOf z), hinj, fun z1 hz1 z2 hz2 hne => ?_⟩
      have hne_i : idxOf z1 ≠ idxOf z2 := fun e_eq => hne (by rw [← hidx z1 hz1, ← hidx z2 hz2, e_eq])
      have h := hT (idxOf z1) (idxOf z2) hne_i
      rwa [hidx z1 hz1, hidx z2 hz2] at h
    · refine ⟨true, fun z => ψ (idxOf z), hinj, fun z1 hz1 z2 hz2 hne => ?_⟩
      have hne_i : idxOf z1 ≠ idxOf z2 := fun e_eq => hne (by rw [← hidx z1 hz1, ← hidx z2 hz2, e_eq])
      have h := hU (idxOf z1) (idxOf z2) hne_i
      rwa [hidx z1 hz1, hidx z2 hz2] at h
  · let e : Fin 16 ↪o Fin 62 := (nbhd4 f q w).orderEmbOfFin hcard
    have hg := symTriangleFree3_of_nbhd4 hf q w e e.injective
      (fun i => orderEmbOfFin_mem _ hcard i)
    obtain ⟨σ, hcol⟩ := clebsch16_classification hg
    let idxOf : Fin 62 → Fin 16 := fun z =>
      if h : ∃ i : Fin 16, e i = z then Classical.choose h else 0
    have hidx : ∀ z ∈ nbhd4 f q w, e (idxOf z) = z := by
      intro z hz
      have hzr : ∃ i : Fin 16, e i = z := by
        have hr : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact mem_coe.mpr hz
        exact hr
      change e (if h : ∃ i : Fin 16, e i = z then Classical.choose h else 0) = z
      rw [dite_true' hzr]
      exact Classical.choose_spec hzr
    have hinj : Set.InjOn (fun z => σ (idxOf z)) (nbhd4 f q w : Set (Fin 62)) := by
      intro z1 hz1 z2 hz2 heq
      have hi := σ.injective heq
      rw [← hidx z1 hz1, ← hidx z2 hz2, hi]
    rcases hcol with hT | hU
    · refine ⟨false, fun z => σ (idxOf z), hinj, fun z1 hz1 z2 hz2 hne => ?_⟩
      have hne_i : idxOf z1 ≠ idxOf z2 := fun e_eq => hne (by rw [← hidx z1 hz1, ← hidx z2 hz2, e_eq])
      have h := hT (idxOf z1) (idxOf z2) hne_i
      rwa [hidx z1 hz1, hidx z2 hz2] at h
    · refine ⟨true, fun z => σ (idxOf z), hinj, fun z1 hz1 z2 hz2 hne => ?_⟩
      have hne_i : idxOf z1 ≠ idxOf z2 := fun e_eq => hne (by rw [← hidx z1 hz1, ← hidx z2 hz2, e_eq])
      have h := hU (idxOf z1) (idxOf z2) hne_i
      rwa [hidx z1 hz1, hidx z2 hz2] at h

/-- 5-way degree state at vertex `w : Fin 62`:
* `e < 4`: `degCol4 f e w ≤ 14` and all other `q' ≠ e` satisfy `15 ≤ degCol4 f q' w`;
* `e = 4`: all four colours satisfy `15 ≤ degCol4 f q' w` (covering `(16, 15, 15, 15)`);
* `e ≥ 5`: unconstrained (`True`). -/
def ExcInv (f : Fin 62 → Fin 62 → Fin 4) (w : Fin 62) (e : ℕ) : Prop :=
  if he : e < 4 then
    degCol4 f ⟨e, he⟩ w ≤ 14 ∧ ∀ q' : Fin 4, q' ≠ ⟨e, he⟩ → 15 ≤ degCol4 f q' w
  else if e = 4 then
    ∀ q' : Fin 4, 15 ≤ degCol4 f q' w
  else
    True

/-- In a triangle-free 4-colouring of `K_62`, if the colour-`q` degree of `w` is at most `14`, then
`ExcInv f w q` holds: each of the other three colour degrees is at least `15`. -/
theorem excInv_of_le_14 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {q : Fin 4} {w : Fin 62} (h14 : degCol4 f q w ≤ 14) :
    ExcInv f w q.val := by
  unfold ExcInv
  rw [dite_true' q.isLt]
  refine ⟨h14, fun q' hne => ?_⟩
  have hsum := sum_degCol4_eq_61 f w
  have hd0 := degCol4_le_16 hf 0 w
  have hd1 := degCol4_le_16 hf 1 w
  have hd2 := degCol4_le_16 hf 2 w
  have hd3 := degCol4_le_16 hf 3 w
  fin_cases q <;> fin_cases q' <;> first | exact (hne rfl).elim | (dsimp at h14 ⊢; omega)

/-- In a triangle-free 4-colouring of `K_62`, every vertex `w` satisfies `ExcInv f w e` for some
`e ≤ 4`. -/
theorem excInv_pentachotomy {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f) (w : Fin 62) :
    ExcInv f w 0 ∨ ExcInv f w 1 ∨ ExcInv f w 2 ∨ ExcInv f w 3 ∨ ExcInv f w 4 := by
  by_cases h0 : degCol4 f 0 w ≤ 14
  · exact Or.inl (excInv_of_le_14 hf (q := 0) h0)
  · by_cases h1 : degCol4 f 1 w ≤ 14
    · exact Or.inr (Or.inl (excInv_of_le_14 hf (q := 1) h1))
    · by_cases h2 : degCol4 f 2 w ≤ 14
      · exact Or.inr (Or.inr (Or.inl (excInv_of_le_14 hf (q := 2) h2)))
      · by_cases h3 : degCol4 f 3 w ≤ 14
        · exact Or.inr (Or.inr (Or.inr (Or.inl (excInv_of_le_14 hf (q := 3) h3))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          unfold ExcInv
          rw [dite_false' (by decide), ite_eq_left rfl]
          intro q'
          fin_cases q'
          · exact Nat.gt_of_not_le h0
          · exact Nat.gt_of_not_le h1
          · exact Nat.gt_of_not_le h2
          · exact Nat.gt_of_not_le h3

/-- From `ExcInv f w e`, the colour-`q` degree of `w` is at least `15` when `e = 4`, or when `e < 4`
and `e ≠ q`. -/
theorem degCol4_ge_15_of_excInv {f : Fin 62 → Fin 62 → Fin 4} {w : Fin 62} {e : ℕ}
    (hexc : ExcInv f w e) (q : Fin 4)
    (hcond : e = 4 ∨ (e < 4 ∧ e ≠ q.val)) :
    15 ≤ degCol4 f q w := by
  unfold ExcInv at hexc
  rcases hcond with rfl | ⟨hlt, hne⟩
  · rw [dite_false' (by decide), ite_eq_left rfl] at hexc
    exact hexc q
  · rw [dite_true' hlt] at hexc
    exact hexc.2 q (fun h => hne (congrArg Fin.val h).symm)


/-- The colouring `f` of `K_62`, read through `emb : Fin V → Fin 62`, agrees with `d`:
`d.V = V ≤ 32`, the colour `f (emb u) (emb w)` of every edge `u w` with `u ≠ w` is still possible in
`d`, and every vertex satisfies `ExcInv` for its recorded state. -/
def SatisfiesDom4 (f : Fin 62 → Fin 62 → Fin 4) (V : ℕ) (emb : Fin V → Fin 62) (d : Dom4) : Prop :=
  d.V = V ∧ V ≤ 32 ∧
  (∀ u w : Fin V, u ≠ w → (d.getAllow (f (emb u) (emb w)).val u.val).testBit w.val = true) ∧
  (∀ u : Fin V, ExcInv f (emb u) (d.exc.get u.val))

private theorem getAllowVec_setAllowVec_same (d : Dom4) {c : ℕ} (hc : c < 4) (v : Vec32 ℕ) :
    (d.setAllowVec c v).getAllowVec c = v := by
  interval_cases c <;> rfl

private theorem getAllowVec_setAllowVec_ne (d : Dom4) {c c' : ℕ} (hc : c < 4) (hc' : c' < 4)
    (hne : c' ≠ c) (v : Vec32 ℕ) :
    (d.setAllowVec c v).getAllowVec c' = d.getAllowVec c' := by
  interval_cases c <;> interval_cases c' <;> first | contradiction | rfl

/-- For a triangle-free colouring `f`, removing colour `c` from edge `a b` preserves `SatisfiesDom4`
when the colour of `a b` under `f` is not `c`. -/
theorem clearEdge_preserves {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {c : ℕ} (hc : c < 4) {a b : ℕ} (ha : a < V) (hb : b < V)
    (hnotc : a ≠ b → (f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩)).val ≠ c) :
    SatisfiesDom4 f V emb (d.clearEdge c a b) := by
  rcases hsat with ⟨hdV, hV32, hedge, hexc⟩
  unfold Dom4.clearEdge
  simp only [withNat_eq, kShl_eq]
  by_cases hab : (a == b) = true
  · rw [ite_bool_true hab]; exact ⟨hdV, hV32, hedge, hexc⟩
  · rw [ite_bool_false hab]
    have hne_ab : a ≠ b := by intro e; subst e; simp at hab
    have hV_eq : (d.setAllowVec c (((d.getAllowVec c).set a
        (clearMask32 ((d.getAllowVec c).get a) (1 <<< b))).set b
        (clearMask32 ((d.getAllowVec c).get b) (1 <<< a)))).V = V := by
      interval_cases c <;> exact hdV
    have hexc_eq : (d.setAllowVec c (((d.getAllowVec c).set a
        (clearMask32 ((d.getAllowVec c).get a) (1 <<< b))).set b
        (clearMask32 ((d.getAllowVec c).get b) (1 <<< a)))).exc = d.exc := by
      interval_cases c <;> rfl
    refine ⟨hV_eq, hV32, fun u w huw => ?_, fun u => by rw [hexc_eq]; exact hexc u⟩
    let q := f (emb u) (emb w)
    have hprev := hedge u w huw
    change ((d.setAllowVec c _).getAllowVec q.val |>.get u.val).testBit w.val = true
    by_cases hqc : q.val = c
    · rw [hqc, getAllowVec_setAllowVec_same d hc]
      rw [hqc] at hprev
      by_cases hub : u.val = b
      · rw [hub, Vec32.get_set_same _ (by omega), testBit_clearMask32 _ _ (by omega)]
        rw [← hub, Bool.and_eq_true]
        refine ⟨hprev, ?_⟩
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        suffices hw_ne_a : a ≠ w.val by simp [hw_ne_a]
        intro hwa
        have hu_eq : u = ⟨b, hb⟩ := Fin.ext hub
        have hw_eq : w = ⟨a, ha⟩ := Fin.ext hwa.symm
        have hsym : (f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩)).val = c := by
          rw [hf.1, ← hu_eq, ← hw_eq]; exact hqc
        exact hnotc hne_ab hsym
      · rw [Vec32.get_set_ne _ (by omega) (by omega) hub]
        by_cases hua : u.val = a
        · rw [hua, Vec32.get_set_same _ (by omega), testBit_clearMask32 _ _ (by omega)]
          rw [← hua, Bool.and_eq_true]
          refine ⟨hprev, ?_⟩
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          suffices hw_ne_b : b ≠ w.val by simp [hw_ne_b]
          intro hwb
          have hu_eq : u = ⟨a, ha⟩ := Fin.ext hua
          have hw_eq : w = ⟨b, hb⟩ := Fin.ext hwb.symm
          have hdir : (f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩)).val = c := by
            rw [← hu_eq, ← hw_eq]; exact hqc
          exact hnotc hne_ab hdir
        · rw [Vec32.get_set_ne _ (by omega) (by omega) hua]
          exact hprev
    · rw [getAllowVec_setAllowVec_ne d hc q.isLt hqc]
      exact hprev

/-- For a triangle-free colouring `f`, pinning edge `a b` to colour `c` preserves `SatisfiesDom4`
when the colour of `a b` under `f` is `c`. -/
theorem pinEdge_preserves {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {a b c : ℕ} (ha : a < V) (hb : b < V) (hc : c < 4)
    (hcol : a ≠ b → (f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩)).val = c) :
    SatisfiesDom4 f V emb (d.pinEdge a b c) := by
  unfold Dom4.pinEdge
  interval_cases c
  · apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    exact clearEdge_preserves hf hsat (by decide) ha hb (fun h => by rw [hcol h]; decide)
  · apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    exact clearEdge_preserves hf hsat (by decide) ha hb (fun h => by rw [hcol h]; decide)
  · apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    exact clearEdge_preserves hf hsat (by decide) ha hb (fun h => by rw [hcol h]; decide)
  · apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    apply clearEdge_preserves hf _ (by decide) ha hb (fun h => by rw [hcol h]; decide)
    exact clearEdge_preserves hf hsat (by decide) ha hb (fun h => by rw [hcol h]; decide)

/-- For a triangle-free colouring `f`, `clearRowMask c x mask` preserves `SatisfiesDom4` when no
edge `x y` with `y ≠ x` in `mask` has colour `c` under `f`. -/
theorem clearRowMask_preserves {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {c x : ℕ} (hc : c < 4) (hx : x < V) (mask : ℕ)
    (hmask : ∀ (y : ℕ) (hy : y < V), y ≠ x → mask.testBit y = true →
      (f (emb ⟨x, hx⟩) (emb ⟨y, hy⟩)).val ≠ c) :
    SatisfiesDom4 f V emb (d.clearRowMask c x mask) := by
  unfold Dom4.clearRowMask
  rw [hsat.1]
  have hloop : ∀ (y rem : ℕ) (acc : Dom4), y + rem = V → SatisfiesDom4 f V emb acc →
      SatisfiesDom4 f V emb (Dom4.clearRowMask.loop c x mask y rem acc) := by
    intro y rem
    induction rem generalizing y with
    | zero => intro acc _ hacc; exact hacc
    | succ r ih =>
      intro acc hsum hacc
      unfold Dom4.clearRowMask.loop
      simp only [kTestBit_eq]
      by_cases hcond : (y != x && mask.testBit y && (acc.getAllow c x).testBit y) = true
      · rw [ite_bool_true hcond, Dom4.withDom4_eq]
        simp only [Bool.and_eq_true, bne_iff_ne] at hcond
        have hy : y < V := by omega
        apply ih (y + 1) _ (by omega)
        exact clearEdge_preserves hf hacc hc hx hy
          (fun hne => hmask y hy hcond.1.1 hcond.1.2)
      · rw [ite_bool_false hcond]
        exact ih (y + 1) _ (by omega) hacc
  exact hloop 0 V d (by omega) hsat

/-- Under `SatisfiesDom4`, every vertex `y` in `d.forced c x` satisfies `y < V`, `y ≠ x` and
`f (emb x) (emb y) = c`. -/
theorem forced_spec {f : Fin 62 → Fin 62 → Fin 4} {V : ℕ} {emb : Fin V → Fin 62}
    {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    (c : Fin 4) {x : ℕ} (hx : x < V) {y : ℕ}
    (hbit : (d.forced c.val x).testBit y = true) :
    ∃ hy : y < V, y ≠ x ∧ f (emb ⟨x, hx⟩) (emb ⟨y, hy⟩) = c := by
  rcases hsat with ⟨hdV, hV32, hedge, _⟩
  unfold Dom4.forced at hbit
  simp only [kAnd_eq, kShl_eq, Nat.testBit_and, Bool.and_eq_true] at hbit
  rcases hbit with ⟨⟨⟨hvm, hnx⟩, _⟩, hno⟩
  rw [hdV, testBit_vMask, decide_eq_true_eq] at hvm
  have hy32 : y < 32 := by omega
  rw [testBit_compl32 _ hy32, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hnx
  have hyx : y ≠ x := by intro e; subst e; simp at hnx
  refine ⟨hvm, hyx, ?_⟩
  rw [testBit_compl32 _ hy32] at hno
  let q := f (emb ⟨x, hx⟩) (emb ⟨y, hvm⟩)
  have hallow_q : (d.getAllow q.val x).testBit y = true :=
    hedge ⟨x, hx⟩ ⟨y, hvm⟩ (fun e => hyx (congrArg Fin.val e).symm)
  by_contra hqc
  have hoth : (d.others c.val x).testBit y = true := by
    have hhelper : ∀ (c1 q1 : Fin 4), q1 ≠ c1 → (d.getAllow q1.val x).testBit y = true →
        (d.others c1.val x).testBit y = true := by
      intro c1 q1 hne1 hal1
      unfold Dom4.others
      simp only [kOr_eq]
      fin_cases c1 <;> fin_cases q1 <;>
        first | exact (hne1 rfl).elim | (dsimp at hal1 ⊢; simp [Nat.testBit_or, hal1])
    exact hhelper c q hqc hallow_q
  rw [hoth] at hno; simp at hno

/-- `d.forced c x` has no set bit at positions `d.V` to `31`. -/
theorem forced_high_clear (d : Dom4) (c x : ℕ) :
    ∀ j : ℕ, d.V ≤ j → j < 32 → (d.forced c x).testBit j = false := by
  intro j hj _
  unfold Dom4.forced
  simp only [kAnd_eq, kShl_eq, Nat.testBit_and, testBit_vMask]
  have hnot : decide (j < d.V) = false := decide_eq_false (by omega)
  simp [hnot]

/-- Under `SatisfiesDom4` with `emb` injective, the number of edges at `x` forced to colour `c` is
at most the colour-`c` degree of `emb x`. -/
theorem pop32_forced_le_degCol4 {f : Fin 62 → Fin 62 → Fin 4} {V : ℕ}
    {emb : Fin V → Fin 62} (hemb : Function.Injective emb)
    {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    (c : Fin 4) {x : ℕ} (hx : x < V) :
    pop32 (d.forced c.val x) ≤ degCol4 f c (emb ⟨x, hx⟩) := by
  have hdV : d.V = V := hsat.1
  have hV32 : d.V ≤ 32 := by rw [hdV]; exact hsat.2.1
  rw [pop32_eq_card_of_high_clear hV32 _ (forced_high_clear d c.val x), hdV]
  let S := (range V).filter fun y => (d.forced c.val x).testBit y
  let g : ℕ → Fin 62 := fun y => if hy : y < V then emb ⟨y, hy⟩ else 0
  have hsub : S.image g ⊆ nbhd4 f c (emb ⟨x, hx⟩) := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hyS, rfl⟩
    obtain ⟨_, hbit⟩ := mem_filter.mp hyS
    obtain ⟨hyV, hyx, hfc⟩ := forced_spec hsat c hx hbit
    dsimp only [g]; rw [dite_true' hyV]
    exact mem_filter.mpr ⟨mem_univ _, fun e => hyx (congrArg Fin.val (hemb e)), hfc⟩
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro y1 hy1 y2 hy2 heq
    have h1 : y1 < V := mem_range.mp (mem_filter.mp hy1).1
    have h2 : y2 < V := mem_range.mp (mem_filter.mp hy2).1
    dsimp only [g] at heq
    rw [dite_true' h1, dite_true' h2] at heq
    exact congrArg Fin.val (hemb heq)
  unfold degCol4
  calc S.card = (S.image g).card := (card_image_of_injOn hinj).symm
    _ ≤ (nbhd4 f c (emb ⟨x, hx⟩)).card := card_le_card hsub

private theorem checkCoreLoop_sound {validMask coreLo coreHi : ℕ} :
    ∀ (i rem seen : ℕ),
      (∀ k : ℕ, k < i → seen.testBit (coreVert coreLo coreHi k) = true) →
      checkCoreLoop validMask coreLo coreHi i rem seen = true →
      (∀ j : ℕ, i ≤ j → j < i + rem → validMask.testBit (coreVert coreLo coreHi j) = true) ∧
      (∀ k j : ℕ, k < j → i ≤ j → j < i + rem →
        coreVert coreLo coreHi k ≠ coreVert coreLo coreHi j) := by
  intro i rem
  induction rem generalizing i with
  | zero =>
    intro seen _ _
    exact ⟨fun _ h1 h2 => by omega, fun _ _ _ h1 h2 => by omega⟩
  | succ r ih =>
    intro seen hseen hchk
    unfold checkCoreLoop at hchk
    simp only [kTestBit_eq, kOr_eq, kShl_eq] at hchk
    let v := coreVert coreLo coreHi i
    by_cases hbad : (!validMask.testBit v || seen.testBit v) = true
    · rw [ite_bool_true hbad] at hchk; contradiction
    · rw [ite_bool_false hbad] at hchk
      have hv_valid : validMask.testBit v = true := by
        cases h : validMask.testBit v
        · simp [h] at hbad
        · rfl
      have hv_unseen : seen.testBit v = false := by
        cases h : seen.testBit v
        · rfl
        · simp [h] at hbad
      have hseen' : ∀ k : ℕ, k < i + 1 →
          (seen ||| (1 <<< v)).testBit (coreVert coreLo coreHi k) = true := by
        intro k hk
        rw [Nat.testBit_or]
        by_cases hki : k = i
        · subst hki
          have hself : ((1 <<< v).testBit v) = true := by
            rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; exact decide_eq_true rfl
          rw [hself, Bool.or_true]
        · rw [hseen k (by omega), Bool.true_or]
      obtain ⟨hval_rest, hinj_rest⟩ := ih (i + 1) (seen ||| (1 <<< v)) hseen' hchk
      refine ⟨fun j hij hjlt => ?_, fun k j hkj hij hjlt => ?_⟩
      · by_cases hji : j = i
        · subst hji; exact hv_valid
        · exact hval_rest j (by omega) (by omega)
      · by_cases hji : j = i
        · subst hji
          intro heq
          have hs := hseen k hkj
          rw [heq] at hs
          change seen.testBit v = true at hs
          rw [hv_unseen] at hs; contradiction
        · exact hinj_rest k j hkj (by omega) (by omega)

/-- A successful `checkCoreSub` gives `2 ≤ mk ≤ 16`, membership of each of the first `mk` core
vertices in `validMask`, and their pairwise distinctness. -/
theorem checkCoreSub_sound {validMask mk coreLo coreHi : ℕ}
    (h : checkCoreSub validMask mk coreLo coreHi = true) :
    2 ≤ mk ∧ mk ≤ 16 ∧
    (∀ i : Fin mk, validMask.testBit (coreVert coreLo coreHi i.val) = true) ∧
    (∀ i j : Fin mk, i ≠ j → coreVert coreLo coreHi i.val ≠ coreVert coreLo coreHi j.val) := by
  unfold checkCoreSub at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, h16⟩, hloop⟩ := h
  obtain ⟨hval, hinj⟩ := checkCoreLoop_sound 0 mk 0 (fun _ hk => by omega) hloop
  refine ⟨h2, h16, fun i => hval i.val (by omega) (by have := i.isLt; omega), fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact hinj i.val j.val hlt (by omega) (by have := j.isLt; omega)
  · exact (hinj j.val i.val hgt (by omega) (by have := i.isLt; omega)).symm

/-- If `c ≠ q` and bit `c` of `gd` is set, then bit `compressCol q c` of `localMaskOfDom q gd` is
set. -/
theorem localMaskOfDom_testBit {q c : Fin 4} (hcq : c ≠ q) {gd : ℕ}
    (hgd : gd.testBit c.val = true) :
    (localMaskOfDom q.val gd).testBit (compressCol q c).val = true := by
  have hpal : palAt q.val (compressCol q c).val = c.val := by
    rw [palAt_eq_succAbove q (compressCol q c), succAbove_compressCol q c hcq]
  generalize compressCol q c = lc at hpal ⊢
  fin_cases lc
  · dsimp at hpal ⊢; unfold localMaskOfDom; simp only [withNat_eq, kTestBit_eq, kOr_eq]
    rw [Nat.testBit_or, Nat.testBit_or, hpal, ite_bool_true hgd]
    have hb : (1 : ℕ).testBit 0 = true := by decide
    rw [hb]; simp
  · dsimp at hpal ⊢; unfold localMaskOfDom; simp only [withNat_eq, kTestBit_eq, kOr_eq]
    rw [Nat.testBit_or, Nat.testBit_or, hpal, ite_bool_true hgd]
    have hb : (2 : ℕ).testBit 1 = true := by decide
    rw [hb]; simp
  · dsimp at hpal ⊢; unfold localMaskOfDom; simp only [withNat_eq, kTestBit_eq, kOr_eq]
    rw [Nat.testBit_or, Nat.testBit_or, hpal, ite_bool_true hgd]
    have hb : (4 : ℕ).testBit 2 = true := by decide
    rw [hb]; simp

private theorem buildSubRow_get (d : Dom4) (q : ℕ) (useOv : Bool) (ovA ovB ovC : ℕ)
    (coreLo coreHi u : ℕ) :
    ∀ (j0 rem : ℕ) (row : Vec16 ℕ) (j : ℕ), j0 + rem ≤ 16 → j < 16 →
      (buildSubRow d q useOv ovA ovB ovC coreLo coreHi u j0 rem row).get j =
      if j0 ≤ j ∧ j < j0 + rem then
        let v := coreVert coreLo coreHi j
        let gd :=
          if useOv && ((u == ovA && v == ovB) || (u == ovB && v == ovA)) then 1 <<< ovC
          else d.edgeDom u v
        localMaskOfDom q gd
      else row.get j := by
  intro j0 rem
  induction rem generalizing j0 with
  | zero =>
    intro row j _ _
    simp [buildSubRow]
  | succ r ih =>
    intro row j hle hj16
    unfold buildSubRow
    simp only [withNat_eq, kShl_eq]
    rw [ih (j0 + 1) _ j (by omega) hj16]
    by_cases h1 : j0 + 1 ≤ j ∧ j < j0 + 1 + r
    · rw [ite_eq_left h1, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h1]
      by_cases heq : j = j0
      · have h2 : j0 ≤ j ∧ j < j0 + (r + 1) := ⟨by omega, by omega⟩
        rw [ite_eq_left h2, heq, Vec16.get_set_same _ (by omega)]
      · have hnot2 : ¬ (j0 ≤ j ∧ j < j0 + (r + 1)) := by omega
        rw [ite_eq_right hnot2, Vec16.get_set_ne _ (by omega) hj16 heq]

/-- For `i < j < mk ≤ 16`, entry `(i, j)` of `buildSubMat` is `localMaskOfDom q` of the colour mask
of the edge between core vertices `i` and `j`, which is `1 <<< ovC` for the overridden edge and
`d.edgeDom` otherwise. -/
theorem buildSubMat_get (d : Dom4) (q : ℕ) (useOv : Bool) (ovA ovB ovC : ℕ)
    {mk : ℕ} (hmk : mk ≤ 16) (coreLo coreHi : ℕ) {i j : ℕ} (hij : i < j) (hj : j < mk) :
    ((buildSubMat d q useOv ovA ovB ovC mk coreLo coreHi).get i).get j =
    let u := coreVert coreLo coreHi i
    let v := coreVert coreLo coreHi j
    let gd :=
      if useOv && ((u == ovA && v == ovB) || (u == ovB && v == ovA)) then 1 <<< ovC
      else d.edgeDom u v
    localMaskOfDom q gd := by
  unfold buildSubMat
  have hloop : ∀ (i0 rem : ℕ) (mat : Vec16 (Vec16 ℕ)), i0 + rem = mk →
      (buildSubMat.loop d q useOv ovA ovB ovC mk coreLo coreHi i0 rem mat).get i =
      if i0 ≤ i then
        buildSubRow d q useOv ovA ovB ovC coreLo coreHi (coreVert coreLo coreHi i)
          (i + 1) (mk - (i + 1)) (Vec16.replicate 0)
      else mat.get i := by
    intro i0 rem
    induction rem generalizing i0 with
    | zero =>
      intro mat hsum
      have hni : ¬ (i0 ≤ i) := by omega
      simp [buildSubMat.loop, hni]
    | succ r ih =>
      intro mat hsum
      unfold buildSubMat.loop
      rw [withVec16_eq, ih (i0 + 1) _ (by omega)]
      by_cases h1 : i0 + 1 ≤ i
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases heq : i = i0
        · rw [heq, ite_eq_left le_rfl, Vec16.get_set_same _ (by omega)]
        · have hnot2 : ¬ (i0 ≤ i) := by omega
          rw [ite_eq_right hnot2, Vec16.get_set_ne _ (by omega) (by omega) heq]
  rw [hloop 0 mk _ (by omega), ite_eq_left (Nat.zero_le i)]
  rw [buildSubRow_get _ _ _ _ _ _ _ _ _ (i + 1) (mk - (i + 1)) _ j (by omega) (by omega)]
  rw [ite_eq_left ⟨by omega, by omega⟩]

/-- Under `SatisfiesDom4`, the colour of edge `u v` (`u ≠ v`) under `f` is in `d.edgeDom u v`. -/
theorem edgeDom_testBit_of_satisfies {f : Fin 62 → Fin 62 → Fin 4} {V : ℕ}
    {emb : Fin V → Fin 62} {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {u v : ℕ} (hu : u < V) (hv : v < V) (huv : u ≠ v) :
    (d.edgeDom u v).testBit (f (emb ⟨u, hu⟩) (emb ⟨v, hv⟩)).val = true := by
  have hallow := hsat.2.2.1 ⟨u, hu⟩ ⟨v, hv⟩ (fun e => huv (congrArg Fin.val e))
  unfold Dom4.edgeDom
  simp only [kTestBit_eq, kOr_eq]
  generalize hq : f (emb ⟨u, hu⟩) (emb ⟨v, hv⟩) = q at hallow ⊢
  fin_cases q
  · dsimp at hallow ⊢
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, ite_bool_true hallow]
    have hb : (1 : ℕ).testBit 0 = true := by decide
    rw [hb]; simp
  · dsimp at hallow ⊢
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, ite_bool_true hallow]
    have hb : (2 : ℕ).testBit 1 = true := by decide
    rw [hb]; simp
  · dsimp at hallow ⊢
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, ite_bool_true hallow]
    have hb : (4 : ℕ).testBit 2 = true := by decide
    rw [hb]; simp
  · dsimp at hallow ⊢
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, ite_bool_true hallow]
    have hb : (8 : ℕ).testBit 3 = true := by decide
    rw [hb]; simp

private theorem degCol4_ge_15_of_witness {f : Fin 62 → Fin 62 → Fin 4} {V : ℕ}
    {emb : Fin V → Fin 62} (hemb : Function.Injective emb)
    {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {x q : ℕ} (hx : x < V) (hq : q < 4)
    (hw : hasDegGe15Witness d x q = true) :
    15 ≤ degCol4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) := by
  unfold hasDegGe15Witness at hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hw
  rcases hw with (hpop | he4) | ⟨he4, hneq⟩
  · exact le_trans hpop (pop32_forced_le_degCol4 hemb hsat ⟨q, hq⟩ hx)
  · exact degCol4_ge_15_of_excInv (hsat.2.2.2 ⟨x, hx⟩) ⟨q, hq⟩ (Or.inl he4)
  · exact degCol4_ge_15_of_excInv (hsat.2.2.2 ⟨x, hx⟩) ⟨q, hq⟩ (Or.inr ⟨he4, hneq⟩)

private theorem checkFailCore_not_ge_15 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} (hemb : Function.Injective emb)
    {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {x q mk coreLo coreHi : ℕ}
    (hfc : checkFailCore d x q mk coreLo coreHi = true) :
    ∃ (hx : x < V) (hq : q < 4), degCol4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) ≤ 14 := by
  unfold checkFailCore at hfc
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hfc
  rcases hfc with ⟨⟨⟨hx_dV, hq⟩, hcore⟩, hnoemb⟩
  have hx : x < V := by rw [← hsat.1]; exact hx_dV
  refine ⟨hx, hq, ?_⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨isU, ψ, hψ_inj, hψ_col⟩ := embeds_of_degCol4_ge_15 hf ⟨q, hq⟩ (emb ⟨x, hx⟩) (by omega)
  obtain ⟨_, hmk16, hcore_mem, hcore_inj⟩ := checkCoreSub_sound hcore
  have hcv : ∀ i : Fin mk,
      ∃ hv : coreVert coreLo coreHi i.val < V,
        emb ⟨coreVert coreLo coreHi i.val, hv⟩ ∈ nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) := by
    intro i
    obtain ⟨hv, hne, hcol⟩ := forced_spec hsat ⟨q, hq⟩ hx (hcore_mem i)
    exact ⟨hv, mem_filter.mpr ⟨mem_univ _, fun e => hne (congrArg Fin.val (hemb e)), hcol⟩⟩
  let wOf : Fin mk → Fin 62 := fun i => emb ⟨coreVert coreLo coreHi i.val, (hcv i).1⟩
  have hw_mem : ∀ i : Fin mk, wOf i ∈ nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) := fun i => (hcv i).2
  have hw_inj : Function.Injective wOf := by
    intro i j heq
    have h1 := congrArg Fin.val (hemb heq)
    dsimp at h1
    by_contra hij
    exact hcore_inj i j hij h1
  let φ : Fin mk → Fin 16 := fun i => ψ (wOf i)
  have hφ_inj : Function.Injective φ := fun i j heq =>
    hw_inj (hψ_inj (hw_mem i) (hw_mem j) heq)
  have hcompat : ∀ i j : Fin mk, i.val < j.val →
      ((((buildSubMat d q false 0 0 0 mk coreLo coreHi).get i.val).get j.val).testBit
        ((if isU then clebschU16 else clebschT16) (φ i) (φ j)).val) = true := by
    intro i j hij
    rw [buildSubMat_get d q false 0 0 0 hmk16 coreLo coreHi hij j.isLt]
    dsimp only [Bool.false_and, ↓reduceIte]
    have hij_ne : i ≠ j := fun e => by rw [e] at hij; omega
    have hcv_ne : coreVert coreLo coreHi i.val ≠ coreVert coreLo coreHi j.val := hcore_inj i j hij_ne
    have hcol_eq := hψ_col (wOf i) (hw_mem i) (wOf j) (hw_mem j) (hw_inj.ne hij_ne)
    rw [← hcol_eq]
    have hnotq : f (wOf i) (wOf j) ≠ ⟨q, hq⟩ := by
      intro hfq
      obtain ⟨_, h1, hq1⟩ := mem_filter.mp (hw_mem i)
      obtain ⟨_, h2, hq2⟩ := mem_filter.mp (hw_mem j)
      exact hf.2 (emb ⟨x, hx⟩) (wOf i) (wOf j) h1.symm (hw_inj.ne hij_ne) h2.symm
        ⟨hq1.trans hfq.symm, hq1.trans hq2.symm⟩
    exact localMaskOfDom_testBit (q := ⟨q, hq⟩) hnotq
      (edgeDom_testBit_of_satisfies hsat (hcv i).1 (hcv j).1 hcv_ne)
  have hemb_true := canEmbed16_complete hmk16 _ isU φ hφ_inj hcompat
  rw [hemb_true] at hnoemb; contradiction

private theorem checkEraseStep_not_col {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} (hemb : Function.Injective emb)
    {d : Dom4} (hsat : SatisfiesDom4 f V emb d)
    {x q a b c mk coreLo coreHi : ℕ}
    (her : checkEraseStep d x q a b c mk coreLo coreHi = true) :
    ∃ (_ : c < 4) (ha : a < V) (hb : b < V),
      (f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩)).val ≠ c := by
  unfold checkEraseStep at her
  simp only [withNat_eq, kOr_eq, kShl_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne] at her
  rcases her with ⟨⟨⟨⟨⟨⟨⟨⟨hx_dV, hq⟩, ha_dV⟩, hb_dV⟩, hab⟩, hc⟩, hwit⟩, hcore⟩, hnoemb⟩
  have hx : x < V := by rw [← hsat.1]; exact hx_dV
  have ha : a < V := by rw [← hsat.1]; exact ha_dV
  have hb : b < V := by rw [← hsat.1]; exact hb_dV
  refine ⟨hc, ha, hb, fun hfab => ?_⟩
  have h15 := degCol4_ge_15_of_witness hemb hsat hx hq hwit
  obtain ⟨isU, ψ, hψ_inj, hψ_col⟩ := embeds_of_degCol4_ge_15 hf ⟨q, hq⟩ (emb ⟨x, hx⟩) h15
  obtain ⟨_, hmk16, hcore_mem, hcore_inj⟩ := checkCoreSub_sound hcore
  have hcv : ∀ i : Fin mk,
      ∃ hv : coreVert coreLo coreHi i.val < V,
        emb ⟨coreVert coreLo coreHi i.val, hv⟩ ∈ nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) := by
    intro i
    have hbit := hcore_mem i
    simp only [beq_iff_eq] at hbit
    by_cases hax : a = x ∧ c = q
    · rw [ite_eq_left hax, Nat.testBit_or, Bool.or_eq_true] at hbit
      rcases hbit with hfq | heqb
      · obtain ⟨hv, hne, hcol⟩ := forced_spec hsat ⟨q, hq⟩ hx hfq
        exact ⟨hv, mem_filter.mpr ⟨mem_univ _, fun e => hne (congrArg Fin.val (hemb e)), hcol⟩⟩
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at heqb
        refine ⟨heqb ▸ hb, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
        · intro e
          have h1 := congrArg Fin.val (hemb e)
          dsimp at h1; omega
        · have hex : (⟨x, hx⟩ : Fin V) = ⟨a, ha⟩ := Fin.ext hax.1.symm
          have heb : (⟨coreVert coreLo coreHi i.val, heqb ▸ hb⟩ : Fin V) = ⟨b, hb⟩ := Fin.ext heqb.symm
          rw [hex, heb]
          exact Fin.ext (hfab.trans hax.2)
    · rw [ite_eq_right hax] at hbit
      by_cases hbx : b = x ∧ c = q
      · rw [ite_eq_left hbx, Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hfq | heqa
        · obtain ⟨hv, hne, hcol⟩ := forced_spec hsat ⟨q, hq⟩ hx hfq
          exact ⟨hv, mem_filter.mpr ⟨mem_univ _, fun e => hne (congrArg Fin.val (hemb e)), hcol⟩⟩
        · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at heqa
          refine ⟨heqa ▸ ha, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
          · intro e
            have h1 := congrArg Fin.val (hemb e)
            dsimp at h1; omega
          · have hex : (⟨x, hx⟩ : Fin V) = ⟨b, hb⟩ := Fin.ext hbx.1.symm
            have hea : (⟨coreVert coreLo coreHi i.val, heqa ▸ ha⟩ : Fin V) = ⟨a, ha⟩ := Fin.ext heqa.symm
            rw [hex, hea, hf.1]
            exact Fin.ext (hfab.trans hbx.2)
      · rw [ite_eq_right hbx] at hbit
        obtain ⟨hv, hne, hcol⟩ := forced_spec hsat ⟨q, hq⟩ hx hbit
        exact ⟨hv, mem_filter.mpr ⟨mem_univ _, fun e => hne (congrArg Fin.val (hemb e)), hcol⟩⟩
  let wOf : Fin mk → Fin 62 := fun i => emb ⟨coreVert coreLo coreHi i.val, (hcv i).1⟩
  have hw_mem : ∀ i : Fin mk, wOf i ∈ nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) := fun i => (hcv i).2
  have hw_inj : Function.Injective wOf := by
    intro i j heq
    have h1 := congrArg Fin.val (hemb heq)
    dsimp at h1
    by_contra hij
    exact hcore_inj i j hij h1
  let φ : Fin mk → Fin 16 := fun i => ψ (wOf i)
  have hφ_inj : Function.Injective φ := fun i j heq =>
    hw_inj (hψ_inj (hw_mem i) (hw_mem j) heq)
  have hcompat : ∀ i j : Fin mk, i.val < j.val →
      ((((buildSubMat d q true a b c mk coreLo coreHi).get i.val).get j.val).testBit
        ((if isU then clebschU16 else clebschT16) (φ i) (φ j)).val) = true := by
    intro i j hij
    rw [buildSubMat_get d q true a b c hmk16 coreLo coreHi hij j.isLt]
    have hij_ne : i ≠ j := fun e => by rw [e] at hij; omega
    have hcv_ne : coreVert coreLo coreHi i.val ≠ coreVert coreLo coreHi j.val := hcore_inj i j hij_ne
    have hcol_eq := hψ_col (wOf i) (hw_mem i) (wOf j) (hw_mem j) (hw_inj.ne hij_ne)
    rw [← hcol_eq]
    have hnotq : f (wOf i) (wOf j) ≠ ⟨q, hq⟩ := by
      intro hfq
      obtain ⟨_, h1, hq1⟩ := mem_filter.mp (hw_mem i)
      obtain ⟨_, h2, hq2⟩ := mem_filter.mp (hw_mem j)
      exact hf.2 (emb ⟨x, hx⟩) (wOf i) (wOf j) h1.symm (hw_inj.ne hij_ne) h2.symm
        ⟨hq1.trans hfq.symm, hq1.trans hq2.symm⟩
    apply localMaskOfDom_testBit (q := ⟨q, hq⟩) hnotq
    simp only [Bool.true_and]
    by_cases hov : ((coreVert coreLo coreHi i.val == a && coreVert coreLo coreHi j.val == b) ||
        (coreVert coreLo coreHi i.val == b && coreVert coreLo coreHi j.val == a)) = true
    · rw [ite_bool_true hov, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hov
      rcases hov with ⟨hia, hjb⟩ | ⟨hib, hja⟩
      · have hi_eq : (⟨coreVert coreLo coreHi i.val, (hcv i).1⟩ : Fin V) = ⟨a, ha⟩ := Fin.ext hia
        have hj_eq : (⟨coreVert coreLo coreHi j.val, (hcv j).1⟩ : Fin V) = ⟨b, hb⟩ := Fin.ext hjb
        dsimp only [wOf]; rw [hi_eq, hj_eq]; exact hfab.symm
      · have hi_eq : (⟨coreVert coreLo coreHi i.val, (hcv i).1⟩ : Fin V) = ⟨b, hb⟩ := Fin.ext hib
        have hj_eq : (⟨coreVert coreLo coreHi j.val, (hcv j).1⟩ : Fin V) = ⟨a, ha⟩ := Fin.ext hja
        dsimp only [wOf]; rw [hi_eq, hj_eq, hf.1]; exact hfab.symm
    · rw [ite_bool_false hov]
      exact edgeDom_testBit_of_satisfies hsat (hcv i).1 (hcv j).1 hcv_ne
  have hemb_true := canEmbed16_complete hmk16 _ isU φ hφ_inj hcompat
  rw [hemb_true] at hnoemb; contradiction

/-- **Soundness of `checkHTree`**: no valid triangle-free 4-colouring of `K_62` with an injective
embedding `emb : Fin V → Fin 62` satisfying `d` can accept a verified refutation tree `t`. -/
theorem checkHTree_sound {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} (hemb : Function.Injective emb)
    {d : Dom4} {t : HTree} (hsat : SatisfiesDom4 f V emb d)
    (hchk : checkHTree d t = true) : False := by
  induction t generalizing d with
  | skip => unfold checkHTree at hchk; contradiction
  | deadRow x =>
    unfold checkHTree at hchk
    simp only [kAnd_eq, kOr_eq, kShl_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    obtain ⟨hx_dV, hne_mask⟩ := hchk
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    apply hne_mask
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    by_cases hj : j < d.V
    · have hvm : ((1 <<< d.V) - 1).testBit j = true := by
        rw [testBit_vMask]; exact decide_eq_true hj
      rw [hvm, Bool.and_true]
      simp only [Nat.testBit_or]
      by_cases hjx : j = x
      · subst hjx
        have hself : ((1 <<< j).testBit j) = true := by
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
        simp [hself]
      · have hjV : j < V := by rw [← hsat.1]; exact hj
        have hallow := hsat.2.2.1 ⟨x, hx⟩ ⟨j, hjV⟩ (fun e => hjx (congrArg Fin.val e).symm)
        generalize f (emb ⟨x, hx⟩) (emb ⟨j, hjV⟩) = q at hallow
        fin_cases q <;> { dsimp at hallow; simp [hallow] }
    · have hvm : ((1 <<< d.V) - 1).testBit j = false := by
        rw [testBit_vMask]; exact decide_eq_false hj
      simp [hvm]
  | degOver16 x c =>
    unfold checkHTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hx_dV, hc⟩, hgt⟩ := hchk
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    have hle1 := pop32_forced_le_degCol4 hemb hsat ⟨c, hc⟩ hx
    have hle2 := degCol4_le_16 hf ⟨c, hc⟩ (emb ⟨x, hx⟩)
    dsimp only at hle1
    omega
  | excOver14 x =>
    unfold checkHTree at hchk
    simp only [withNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hx_dV, he⟩, hgt⟩ := hchk
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    have hle := pop32_forced_le_degCol4 hemb hsat ⟨d.exc.get x, he⟩ hx
    have hexc := hsat.2.2.2 ⟨x, hx⟩
    dsimp only at hle hexc
    unfold ExcInv at hexc
    rw [dite_true' he] at hexc
    have h14 := hexc.1
    omega
  | subdegOver5 x q u c2 =>
    unfold checkHTree at hchk
    simp only [withNat_eq, kTestBit_eq, kAnd_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hx_dV, hq⟩, hu_dV⟩, hc2⟩, hc2q⟩, hfu⟩, hgt⟩
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    have hu : u < V := by rw [← hsat.1]; exact hu_dV
    obtain ⟨_, hux, hf_xu⟩ := forced_spec hsat ⟨q, hq⟩ hx hfu
    have hu_nb : emb ⟨u, hu⟩ ∈ nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) :=
      mem_filter.mpr ⟨mem_univ _, fun e => hux (congrArg Fin.val (hemb e)), hf_xu⟩
    have h5 := subdeg_nbhd4_le_5 hf ⟨q, hq⟩ (emb ⟨x, hx⟩) (emb ⟨u, hu⟩) hu_nb ⟨c2, hc2⟩
      (fun e => hc2q (congrArg Fin.val e))
    have hV32 : d.V ≤ 32 := by rw [hsat.1]; exact hsat.2.1
    have hpop : pop32 (d.forced c2 u &&& d.forced q x) =
        ((range V).filter fun y => (d.forced c2 u &&& d.forced q x).testBit y).card := by
      rw [← hsat.1]
      exact pop32_eq_card_of_high_clear hV32 _ fun j hj hj32 => by
        rw [Nat.testBit_and, forced_high_clear d q x j hj hj32, Bool.and_false]
    let S := (range V).filter fun y => (d.forced c2 u &&& d.forced q x).testBit y
    let g : ℕ → Fin 62 := fun y => if hy : y < V then emb ⟨y, hy⟩ else 0
    have hsub : S.image g ⊆ (nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩)).filter
        (fun z => z ≠ emb ⟨u, hu⟩ ∧ f (emb ⟨u, hu⟩) z = ⟨c2, hc2⟩) := by
      intro z hz
      rcases mem_image.mp hz with ⟨y, hyS, rfl⟩
      obtain ⟨_, hbit⟩ := mem_filter.mp hyS
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      obtain ⟨hyV, hyu, hfc2⟩ := forced_spec hsat ⟨c2, hc2⟩ hu hbit.1
      obtain ⟨_, hyx, hfq⟩ := forced_spec hsat ⟨q, hq⟩ hx hbit.2
      dsimp only [g]; rw [dite_true' hyV]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun e => hyx (congrArg Fin.val (hemb e)), hfq⟩,
        fun e => hyu (congrArg Fin.val (hemb e)), hfc2⟩
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro y1 hy1 y2 hy2 heq
      have h1 : y1 < V := mem_range.mp (mem_filter.mp hy1).1
      have h2 : y2 < V := mem_range.mp (mem_filter.mp hy2).1
      dsimp only [g] at heq
      rw [dite_true' h1, dite_true' h2] at heq
      exact congrArg Fin.val (hemb heq)
    have hcard_le : pop32 (d.forced c2 u &&& d.forced q x) ≤
        ((nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩)).filter
          (fun z => z ≠ emb ⟨u, hu⟩ ∧ f (emb ⟨u, hu⟩) z = ⟨c2, hc2⟩)).card := by
      rw [hpop, ← card_image_of_injOn hinj]
      exact card_le_card hsub
    omega
  | failContra10 x q sz coreLo =>
    unfold checkHTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hx, hq, h14⟩ := checkFailCore_not_ge_15 hf hemb hsat hchk.2
    have h15 := degCol4_ge_15_of_witness hemb hsat hx hq hchk.1
    omega
  | failContra16 x q sz coreLo coreHi =>
    unfold checkHTree at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hx, hq, h14⟩ := checkFailCore_not_ge_15 hf hemb hsat hchk.2
    have h15 := degCol4_ge_15_of_witness hemb hsat hx hq hchk.1
    omega
  | triStar x c next ih =>
    unfold checkHTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Dom4.withDom4_eq] at hchk
    obtain ⟨⟨hx_dV, hc⟩, hnext⟩ := hchk
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    apply ih ?_ hnext
    unfold Dom4.applyTriStar
    rw [withNat_eq, hsat.1]
    have hloop : ∀ (u rem : ℕ) (acc : Dom4), u + rem = V → SatisfiesDom4 f V emb acc →
        SatisfiesDom4 f V emb (Dom4.applyTriStar.loop c (d.forced c x) u rem acc) := by
      intro u rem
      induction rem generalizing u with
      | zero => intro acc _ hacc; exact hacc
      | succ r ih_u =>
        intro acc hsum hacc
        unfold Dom4.applyTriStar.loop
        simp only [kTestBit_eq]
        by_cases hfu : (d.forced c x).testBit u = true
        · rw [ite_bool_true hfu]
          obtain ⟨huV, hux, hfxu⟩ := forced_spec hsat (c := ⟨c, hc⟩) hx hfu
          apply ih_u (u + 1) _ (by omega)
          apply clearRowMask_preserves hf hacc hc huV (d.forced c x)
          intro y hy hyu hfy
          obtain ⟨_, hyx, hfxy⟩ := forced_spec hsat (c := ⟨c, hc⟩) hx hfy
          intro hfuy
          have hfc_eq : f (emb ⟨u, huV⟩) (emb ⟨y, hy⟩) = ⟨c, hc⟩ := Fin.ext hfuy
          exact hf.2 (emb ⟨x, hx⟩) (emb ⟨u, huV⟩) (emb ⟨y, hy⟩)
            (fun e => hux (congrArg Fin.val (hemb e)).symm)
            (fun e => hyu (congrArg Fin.val (hemb e)).symm)
            (fun e => hyx (congrArg Fin.val (hemb e)).symm)
            ⟨hfxu.trans hfc_eq.symm, hfxu.trans hfxy.symm⟩
        · rw [ite_bool_false hfu]
          exact ih_u (u + 1) _ (by omega) hacc
    exact hloop 0 V d (by omega) hsat
  | deg16Clear x c next ih =>
    unfold checkHTree at hchk
    simp only [withNat_eq, kAnd_eq, kShl_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Dom4.withDom4_eq] at hchk
    rcases hchk with ⟨⟨⟨hx_dV, hc⟩, hpop16⟩, hnext⟩
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    apply ih ?_ hnext
    apply clearRowMask_preserves hf hsat hc hx
    intro y hy hyx hmask
    simp only [Nat.testBit_and, Bool.and_eq_true] at hmask
    have hy32 : y < 32 := by have := hsat.2.1; omega
    have hnot_fc : (d.forced c x).testBit y = false := by
      have h := hmask.1.2
      rw [testBit_compl32 _ hy32] at h
      simpa using h
    intro hfxy
    -- Since `pop32 (d.forced c x) = 16` and `degCol4 f c (emb x) ≤ 16`, `y` cannot be a 17th neighbour!
    have hV32 : d.V ≤ 32 := by rw [hsat.1]; exact hsat.2.1
    have hpop_eq : ((range V).filter fun z => (d.forced c x).testBit z).card = 16 := by
      rw [← hpop16, ← hsat.1]
      exact (pop32_eq_card_of_high_clear hV32 _ (forced_high_clear d c x)).symm
    let S := insert y ((range V).filter fun z => (d.forced c x).testBit z)
    have hy_notS : y ∉ (range V).filter fun z => (d.forced c x).testBit z := by
      simp [hnot_fc]
    have hScard : S.card = 17 := by rw [card_insert_of_notMem hy_notS, hpop_eq]
    let g : ℕ → Fin 62 := fun z => if hz : z < V then emb ⟨z, hz⟩ else 0
    have hsub : S.image g ⊆ nbhd4 f ⟨c, hc⟩ (emb ⟨x, hx⟩) := by
      intro w hw
      rcases mem_image.mp hw with ⟨z, hzS, rfl⟩
      rcases mem_insert.mp hzS with rfl | hzF
      · dsimp only [g]; rw [dite_true' hy]
        exact mem_filter.mpr ⟨mem_univ _, fun e => hyx (congrArg Fin.val (hemb e)), Fin.ext hfxy⟩
      · obtain ⟨_, hbit⟩ := mem_filter.mp hzF
        obtain ⟨hzV, hzx, hfc⟩ := forced_spec hsat (c := ⟨c, hc⟩) hx hbit
        dsimp only [g]; rw [dite_true' hzV]
        exact mem_filter.mpr ⟨mem_univ _, fun e => hzx (congrArg Fin.val (hemb e)), hfc⟩
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro z1 hz1 z2 hz2 heq
      have h1 : z1 < V := by
        rcases mem_insert.mp (mem_coe.mp hz1) with rfl | h
        · exact hy
        · exact mem_range.mp (mem_filter.mp h).1
      have h2 : z2 < V := by
        rcases mem_insert.mp (mem_coe.mp hz2) with rfl | h
        · exact hy
        · exact mem_range.mp (mem_filter.mp h).1
      dsimp only [g] at heq; rw [dite_true' h1, dite_true' h2] at heq
      exact congrArg Fin.val (hemb heq)
    have h17 : 17 ≤ degCol4 f ⟨c, hc⟩ (emb ⟨x, hx⟩) := by
      unfold degCol4
      rw [← hScard, ← card_image_of_injOn hinj]
      exact card_le_card hsub
    have h16 := degCol4_le_16 hf ⟨c, hc⟩ (emb ⟨x, hx⟩)
    omega
  | exc14Clear x next ih =>
    unfold checkHTree at hchk
    simp only [withNat_eq, kAnd_eq, kShl_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Dom4.withDom4_eq] at hchk
    rcases hchk with ⟨⟨⟨hx_dV, he⟩, hpop14⟩, hnext⟩
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    let e := d.exc.get x
    apply ih ?_ hnext
    apply clearRowMask_preserves hf hsat he hx
    intro y hy hyx hmask
    simp only [Nat.testBit_and, Bool.and_eq_true] at hmask
    have hy32 : y < 32 := by have := hsat.2.1; omega
    have hnot_fc : (d.forced e x).testBit y = false := by
      have h := hmask.1.2
      rw [testBit_compl32 _ hy32] at h
      simpa using h
    intro hfxy
    have hV32 : d.V ≤ 32 := by rw [hsat.1]; exact hsat.2.1
    have hpop_eq : ((range V).filter fun z => (d.forced e x).testBit z).card = 14 := by
      rw [← hpop14, ← hsat.1]
      exact (pop32_eq_card_of_high_clear hV32 _ (forced_high_clear d e x)).symm
    let S := insert y ((range V).filter fun z => (d.forced e x).testBit z)
    have hy_notS : y ∉ (range V).filter fun z => (d.forced e x).testBit z := by
      simp [hnot_fc]
    have hScard : S.card = 15 := by rw [card_insert_of_notMem hy_notS, hpop_eq]
    let g : ℕ → Fin 62 := fun z => if hz : z < V then emb ⟨z, hz⟩ else 0
    have hsub : S.image g ⊆ nbhd4 f ⟨e, he⟩ (emb ⟨x, hx⟩) := by
      intro w hw
      rcases mem_image.mp hw with ⟨z, hzS, rfl⟩
      rcases mem_insert.mp hzS with rfl | hzF
      · dsimp only [g]; rw [dite_true' hy]
        exact mem_filter.mpr ⟨mem_univ _, fun eq_e => hyx (congrArg Fin.val (hemb eq_e)), Fin.ext hfxy⟩
      · obtain ⟨_, hbit⟩ := mem_filter.mp hzF
        obtain ⟨hzV, hzx, hfc⟩ := forced_spec hsat (c := ⟨e, he⟩) hx hbit
        dsimp only [g]; rw [dite_true' hzV]
        exact mem_filter.mpr ⟨mem_univ _, fun eq_e => hzx (congrArg Fin.val (hemb eq_e)), hfc⟩
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro z1 hz1 z2 hz2 heq
      have h1 : z1 < V := by
        rcases mem_insert.mp (mem_coe.mp hz1) with rfl | h
        · exact hy
        · exact mem_range.mp (mem_filter.mp h).1
      have h2 : z2 < V := by
        rcases mem_insert.mp (mem_coe.mp hz2) with rfl | h
        · exact hy
        · exact mem_range.mp (mem_filter.mp h).1
      dsimp only [g] at heq; rw [dite_true' h1, dite_true' h2] at heq
      exact congrArg Fin.val (hemb heq)
    have h15 : 15 ≤ degCol4 f ⟨e, he⟩ (emb ⟨x, hx⟩) := by
      unfold degCol4
      rw [← hScard, ← card_image_of_injOn hinj]
      exact card_le_card hsub
    have hexc := hsat.2.2.2 ⟨x, hx⟩
    dsimp only [e] at h15 hexc
    unfold ExcInv at hexc
    rw [dite_true' he] at hexc
    have h14 := hexc.1
    omega
  | subdeg5Clear x q u c2 next ih =>
    unfold checkHTree at hchk
    simp only [withNat_eq, kTestBit_eq, kAnd_eq, kShl_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Dom4.withDom4_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hx_dV, hq⟩, hu_dV⟩, hc2⟩, hc2q⟩, hfu⟩, hpop5⟩, hnext⟩
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    have hu : u < V := by rw [← hsat.1]; exact hu_dV
    apply ih ?_ hnext
    apply clearRowMask_preserves hf hsat hc2 hu
    intro y hy hyu hmask
    simp only [Nat.testBit_and, Bool.and_eq_true] at hmask
    have hy32 : y < 32 := by have := hsat.2.1; omega
    have hfq_y : (d.forced q x).testBit y = true := hmask.1.1
    have hnot_fc2 : (d.forced c2 u).testBit y = false := by
      have h := hmask.1.2
      rw [testBit_compl32 _ hy32] at h
      simpa using h
    intro hfuy
    obtain ⟨_, hux, hfxu⟩ := forced_spec hsat (c := ⟨q, hq⟩) hx hfu
    have hu_nb : emb ⟨u, hu⟩ ∈ nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩) :=
      mem_filter.mpr ⟨mem_univ _, fun e => hux (congrArg Fin.val (hemb e)), hfxu⟩
    have h5 := subdeg_nbhd4_le_5 hf ⟨q, hq⟩ (emb ⟨x, hx⟩) (emb ⟨u, hu⟩) hu_nb ⟨c2, hc2⟩
      (fun e => hc2q (congrArg Fin.val e))
    have hV32 : d.V ≤ 32 := by rw [hsat.1]; exact hsat.2.1
    have hpop_eq : ((range V).filter fun z => (d.forced c2 u &&& d.forced q x).testBit z).card = 5 := by
      rw [← hpop5, ← hsat.1]
      exact (pop32_eq_card_of_high_clear hV32 _ fun j hj hj32 => by
        rw [Nat.testBit_and, forced_high_clear d q x j hj hj32, Bool.and_false]).symm
    let S := insert y ((range V).filter fun z => (d.forced c2 u &&& d.forced q x).testBit z)
    have hy_notS : y ∉ (range V).filter fun z => (d.forced c2 u &&& d.forced q x).testBit z := by
      simp [Nat.testBit_and, hnot_fc2]
    have hScard : S.card = 6 := by rw [card_insert_of_notMem hy_notS, hpop_eq]
    let g : ℕ → Fin 62 := fun z => if hz : z < V then emb ⟨z, hz⟩ else 0
    have hsub : S.image g ⊆ (nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩)).filter
        (fun z => z ≠ emb ⟨u, hu⟩ ∧ f (emb ⟨u, hu⟩) z = ⟨c2, hc2⟩) := by
      intro w hw
      rcases mem_image.mp hw with ⟨z, hzS, rfl⟩
      rcases mem_insert.mp hzS with rfl | hzF
      · obtain ⟨_, hyx, hfxy⟩ := forced_spec hsat (c := ⟨q, hq⟩) hx hfq_y
        dsimp only [g]; rw [dite_true' hy]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun e => hyx (congrArg Fin.val (hemb e)), hfxy⟩,
          fun e => hyu (congrArg Fin.val (hemb e)), Fin.ext hfuy⟩
      · obtain ⟨_, hbit⟩ := mem_filter.mp hzF
        rw [Nat.testBit_and, Bool.and_eq_true] at hbit
        obtain ⟨hzV, hzu, hfc2⟩ := forced_spec hsat (c := ⟨c2, hc2⟩) hu hbit.1
        obtain ⟨_, hzx, hfq⟩ := forced_spec hsat (c := ⟨q, hq⟩) hx hbit.2
        dsimp only [g]; rw [dite_true' hzV]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun e => hzx (congrArg Fin.val (hemb e)), hfq⟩,
          fun e => hzu (congrArg Fin.val (hemb e)), hfc2⟩
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro z1 hz1 z2 hz2 heq
      have h1 : z1 < V := by
        rcases mem_insert.mp (mem_coe.mp hz1) with rfl | h
        · exact hy
        · exact mem_range.mp (mem_filter.mp h).1
      have h2 : z2 < V := by
        rcases mem_insert.mp (mem_coe.mp hz2) with rfl | h
        · exact hy
        · exact mem_range.mp (mem_filter.mp h).1
      dsimp only [g] at heq; rw [dite_true' h1, dite_true' h2] at heq
      exact congrArg Fin.val (hemb heq)
    have h6 : 6 ≤ ((nbhd4 f ⟨q, hq⟩ (emb ⟨x, hx⟩)).filter
        (fun z => z ≠ emb ⟨u, hu⟩ ∧ f (emb ⟨u, hu⟩) z = ⟨c2, hc2⟩)).card := by
      rw [← hScard, ← card_image_of_injOn hinj]
      exact card_le_card hsub
    omega
  | failExc10 x q sz coreLo next ih =>
    unfold checkHTree at hchk
    simp only [withNat_eq, Bool.and_eq_true, Dom4.withDom4_eq] at hchk
    obtain ⟨⟨_, hfc⟩, hnext⟩ := hchk
    obtain ⟨hx, hq, h14⟩ := checkFailCore_not_ge_15 hf hemb hsat hfc
    apply ih ?_ hnext
    refine ⟨hsat.1, hsat.2.1, hsat.2.2.1, fun u => ?_⟩
    unfold Dom4.setExc
    by_cases hux : u.val = x
    · rw [hux, Vec32.get_set_same _ (by have := hsat.2.1; omega)]
      have hu_eq : u = ⟨x, hx⟩ := Fin.ext hux
      rw [hu_eq]
      exact excInv_of_le_14 hf (q := ⟨q, hq⟩) h14
    · rw [Vec32.get_set_ne _ (by have := hsat.2.1; omega) (by have := hsat.2.1; omega) hux]
      exact hsat.2.2.2 u
  | failExc16 x q sz coreLo coreHi next ih =>
    unfold checkHTree at hchk
    simp only [withNat_eq, Bool.and_eq_true, Dom4.withDom4_eq] at hchk
    obtain ⟨⟨_, hfc⟩, hnext⟩ := hchk
    obtain ⟨hx, hq, h14⟩ := checkFailCore_not_ge_15 hf hemb hsat hfc
    apply ih ?_ hnext
    refine ⟨hsat.1, hsat.2.1, hsat.2.2.1, fun u => ?_⟩
    unfold Dom4.setExc
    by_cases hux : u.val = x
    · rw [hux, Vec32.get_set_same _ (by have := hsat.2.1; omega)]
      have hu_eq : u = ⟨x, hx⟩ := Fin.ext hux
      rw [hu_eq]
      exact excInv_of_le_14 hf (q := ⟨q, hq⟩) h14
    · rw [Vec32.get_set_ne _ (by have := hsat.2.1; omega) (by have := hsat.2.1; omega) hux]
      exact hsat.2.2.2 u
  | erase10 x q a b c sz coreLo next ih =>
    unfold checkHTree at hchk
    simp only [Bool.and_eq_true, Dom4.withDom4_eq] at hchk
    obtain ⟨hc, ha, hb, hnotc⟩ := checkEraseStep_not_col hf hemb hsat hchk.1
    exact ih (clearEdge_preserves hf hsat hc ha hb (fun _ => hnotc)) hchk.2
  | erase16 x q a b c sz coreLo coreHi next ih =>
    unfold checkHTree at hchk
    simp only [Bool.and_eq_true, Dom4.withDom4_eq] at hchk
    obtain ⟨hc, ha, hb, hnotc⟩ := checkEraseStep_not_col hf hemb hsat hchk.1
    exact ih (clearEdge_preserves hf hsat hc ha hb (fun _ => hnotc)) hchk.2
  | splitEdge a b b0 b1 b2 b3 ih0 ih1 ih2 ih3 =>
    unfold checkHTree at hchk
    simp only [withNat_eq, kTestBit_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      Dom4.withDom4_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hab, hb_dV⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩
    have hb : b < V := by rw [← hsat.1]; exact hb_dV
    have ha : a < V := by omega
    have hne : a ≠ b := by omega
    have hbit := edgeDom_testBit_of_satisfies hsat ha hb hne
    generalize hq : f (emb ⟨a, ha⟩) (emb ⟨b, hb⟩) = q at hbit
    fin_cases q
    · dsimp at hbit; rcases hc0 with hf0 | ht0; · rw [hbit] at hf0; contradiction
      exact ih0 (pinEdge_preserves hf hsat ha hb (by decide) (fun _ => by rw [hq])) ht0
    · dsimp at hbit; rcases hc1 with hf1 | ht1; · rw [hbit] at hf1; contradiction
      exact ih1 (pinEdge_preserves hf hsat ha hb (by decide) (fun _ => by rw [hq])) ht1
    · dsimp at hbit; rcases hc2 with hf2 | ht2; · rw [hbit] at hf2; contradiction
      exact ih2 (pinEdge_preserves hf hsat ha hb (by decide) (fun _ => by rw [hq])) ht2
    · dsimp at hbit; rcases hc3 with hf3 | ht3; · rw [hbit] at hf3; contradiction
      exact ih3 (pinEdge_preserves hf hsat ha hb (by decide) (fun _ => by rw [hq])) ht3
  | splitExc x e0 e1 e2 e3 e4 ih0 ih1 ih2 ih3 ih4 =>
    unfold checkHTree at hchk
    simp only [withNat_eq, Bool.and_eq_true, decide_eq_true_eq, Dom4.withDom4_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hx_dV, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩
    have hx : x < V := by rw [← hsat.1]; exact hx_dV
    let cur := d.exc.get x
    have hcur_eq : d.exc.get x = cur := rfl
    rw [hcur_eq] at h0 h1 h2 h3 h4
    have hset : ∀ (e : ℕ), ExcInv f (emb ⟨x, hx⟩) e → SatisfiesDom4 f V emb (d.setExc x e) := by
      intro e he_inv
      refine ⟨hsat.1, hsat.2.1, hsat.2.2.1, fun u => ?_⟩
      unfold Dom4.setExc
      by_cases hux : u.val = x
      · rw [hux, Vec32.get_set_same _ (by have := hsat.2.1; omega)]
        have hu_eq : u = ⟨x, hx⟩ := Fin.ext hux
        rw [hu_eq]; exact he_inv
      · rw [Vec32.get_set_ne _ (by have := hsat.2.1; omega) (by have := hsat.2.1; omega) hux]
        exact hsat.2.2.2 u
    by_cases hcur5 : cur < 5
    · have hcur_inv := hsat.2.2.2 ⟨x, hx⟩
      change ExcInv f (emb ⟨x, hx⟩) cur at hcur_inv
      interval_cases cur
      · rw [ite_eq_right (by decide)] at h0; exact ih0 (hset 0 hcur_inv) h0
      · rw [ite_eq_right (by decide)] at h1; exact ih1 (hset 1 hcur_inv) h1
      · rw [ite_eq_right (by decide)] at h2; exact ih2 (hset 2 hcur_inv) h2
      · rw [ite_eq_right (by decide)] at h3; exact ih3 (hset 3 hcur_inv) h3
      · rw [ite_eq_right (by decide)] at h4; exact ih4 (hset 4 hcur_inv) h4
    · rw [ite_eq_right (fun h => hcur5 h.1)] at h0 h1 h2 h3 h4
      rcases excInv_pentachotomy hf (emb ⟨x, hx⟩) with hi0 | hi1 | hi2 | hi3 | hi4
      · exact ih0 (hset 0 hi0) h0
      · exact ih1 (hset 1 hi1) h1
      · exact ih2 (hset 2 hi2) h2
      · exact ih3 (hset 3 hi3) h3
      · exact ih4 (hset 4 hi4) h4

/-- `tmplCol` agrees with `clebschU16` (when `isU`) or `clebschT16` on distinct vertices. -/
theorem tmplCol_spec :
    ∀ (isU : Bool) (x y : Fin 16), x ≠ y →
      tmplCol isU x.val y.val = ((if isU then clebschU16 else clebschT16) x y).val := by
  decide +kernel

/-- If `checkModelList ms ts = true`, then for a triangle-free 4-colouring `f` of `K_62` no model
`m ∈ ms` has an injective `emb : Fin (34 - m.k) → Fin 62` with
`SatisfiesDom4 f (34 - m.k) emb (initModelDom m)`. -/
theorem checkModelList_sound {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f) :
    ∀ (ms : List ModelSpec) (ts : List HTree),
      checkModelList ms ts = true →
      ∀ m ∈ ms, ∀ (emb : Fin (34 - m.k) → Fin 62),
        Function.Injective emb → SatisfiesDom4 f (34 - m.k) emb (initModelDom m) → False
  | [], [], _, _, hm, _, _, _ => by simp at hm
  | _ :: _, [], hchk, _, _, _, _, _ => by simp [checkModelList] at hchk
  | [], _ :: _, hchk, _, _, _, _, _ => by simp [checkModelList] at hchk
  | m0 :: ms, t0 :: ts, hchk, m, hm, emb, hemb, hsat => by
    unfold checkModelList at hchk
    simp only [Bool.and_eq_true, Dom4.withDom4_eq, initModelDomStrict_eq] at hchk
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact checkHTree_sound hf hemb hsat hchk.1
    · exact checkModelList_sound hf ms ts hchk.2 m hrest emb hemb hsat

end ClassicalSchur.TriangleRamseyFour62
