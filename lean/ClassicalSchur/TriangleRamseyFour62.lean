/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Base
public import ClassicalSchur.TriangleRamseyFour62.OrbitTables
public import ClassicalSchur.TriangleRamseyFour62.Cert0
public import ClassicalSchur.TriangleRamseyFour62.Cert1
public import ClassicalSchur.TriangleRamseyFour62.Cert2
public import ClassicalSchur.TriangleRamseyFour62.Cert3
public import ClassicalSchur.TriangleRamseyFour62.Cert4
public import ClassicalSchur.TriangleRamseyFour62.Cert5

@[expose] public section

/-!
# Zero-LRAT proof of `R_4(3) ≤ 62` and the bound `L(5) ≤ 61`

Proves the bound `R(3, 3, 3, 3) ≤ 62` of Fettes, Kramer and Radziszowski
(`triangleRamsey_four_62 : TriangleRamsey 4 62`) in the Lean kernel, using only the
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external SAT/LRAT
certificates and no `native_decide`. The proof does not use the paper's tables or counts:
the finite list of cases is computed in Lean (`enumMode1Models`) and each case is refuted by
a kernel-checked certificate.

## Method

The reduction follows the route of Fettes, Kramer and Radziszowski through two vertices of
degree `16` in one colour (compare their Proposition 5.4, on good 4-colourings of
`N_4(u) ∪ N_4(v) ∪ {u, v}` whose attaching set has order below `15`).

* `exists_overlap_pair_62`: after a colour permutation, a symmetric triangle-free 4-colouring
  of `K_62` has vertices `u ≠ v` with colour `2` on `uv`, both of degree `16` in colour `3`,
  whose colour-`3` neighbourhoods share `k` vertices with `4 ≤ k ≤ 14`.
* A *Mode-1 model* is a `ModelSpec` in the list `enumMode1Models`: the overlap size `k`, the
  Clebsch colouring (`clebschT16` or `clebschU16`) on each of the two neighbourhoods, and the
  template positions of the `k` shared vertices in each, chosen canonically under the
  automorphisms. `initModelDom m` is its partial colouring of `34 − k` vertices, and
  `exists_mode1_embedding` embeds every pair from the previous step into some model.
* `mode1_models_refuted`: no symmetric triangle-free 4-colouring of `K_62` contains a model;
  each of the 4,148 models is refuted by the certificate shards `Cert0`–`Cert5` through
  `checkModelList_sound`.

## Main results

* `triangleRamsey_four_62`: `TriangleRamsey 4 62` (`R_4(3) ≤ 62`, Fettes–Kramer–Radziszowski,
  *Ars Combinatoria* **72** (2004), 41–63).
* `erProperty_five_61` and `erL_five_le_61`: `ERProperty 5 61` and `erL 5 ≤ 61` (`L(5) ≤ 61`,
  from Proposition 5.3 of Eliahou–Revuelta, *Discrete Math.* **344** (2021), 112332,
  `L(n) ≤ R_{n−1}(3) − 1`, with `R_4(3) ≤ 62`).
-/

namespace ClassicalSchur

open Finset
open ClassicalSchur.Clebsch16
open ClassicalSchur.TriangleRamseyFour62

/-! ### Step 1: Refutation of all 4,148 canonical Mode-1 overlap models -/

private theorem mode1_models_refuted {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {m : ModelSpec} (hm : m ∈ enumMode1Models)
    {emb : Fin (34 - m.k) → Fin 62} (hemb : Function.Injective emb)
    (hsat : SatisfiesDom4 f (34 - m.k) emb (initModelDom m)) : False := by
  rw [enumMode1Models_eq_shards] at hm
  simp only [List.mem_append] at hm
  rcases hm with ((((hm0 | hm1) | hm2) | hm3) | hm4) | hm5
  · obtain ⟨ts, hts⟩ := certsShard0_valid
    exact checkModelList_sound hf _ ts hts m hm0 emb hemb hsat
  · obtain ⟨ts, hts⟩ := certsShard1_valid
    exact checkModelList_sound hf _ ts hts m hm1 emb hemb hsat
  · obtain ⟨ts, hts⟩ := certsShard2_valid
    exact checkModelList_sound hf _ ts hts m hm2 emb hemb hsat
  · obtain ⟨ts, hts⟩ := certsShard3_valid
    exact checkModelList_sound hf _ ts hts m hm3 emb hemb hsat
  · obtain ⟨ts, hts⟩ := certsShard4_valid
    exact checkModelList_sound hf _ ts hts m hm4 emb hemb hsat
  · obtain ⟨ts, hts⟩ := certsShard5_valid
    exact checkModelList_sound hf _ ts hts m hm5 emb hemb hsat

/-! ### Step 2: Analytical degree and overlap reduction on `K_62` -/

private theorem symTriangleFree4_comp_colorPerm {f : Fin 62 → Fin 62 → Fin 4}
    (hf : SymTriangleFree4 f) (π : Equiv.Perm (Fin 4)) :
    SymTriangleFree4 (fun x y => π (f x y)) :=
  ⟨fun x y => congrArg π (hf.1 x y),
   fun x y z hxy hyz hxz ⟨h1, h2⟩ => hf.2 x y z hxy hyz hxz ⟨π.injective h1, π.injective h2⟩⟩

private theorem nbhd4_comp_colorPerm (f : Fin 62 → Fin 62 → Fin 4) (π : Equiv.Perm (Fin 4))
    (q : Fin 4) (w : Fin 62) :
    nbhd4 (fun x y => π (f x y)) (π q) w = nbhd4 f q w := by
  ext z
  simp only [nbhd4, mem_filter, mem_univ, true_and, π.apply_eq_iff_eq]

private theorem degCol4_comp_colorPerm (f : Fin 62 → Fin 62 → Fin 4) (π : Equiv.Perm (Fin 4))
    (q : Fin 4) (w : Fin 62) :
    degCol4 (fun x y => π (f x y)) (π q) w = degCol4 f q w := by
  unfold degCol4
  rw [nbhd4_comp_colorPerm]

/-- Every symmetric triangle-free 4-colouring of `K_62` admits a colour-permuted copy `f2` and two
distinct vertices `u ≠ v` with `f2 u v = 2`, `degCol4 f2 3 u = 16`, `degCol4 f2 3 v = 16`, and
`4 ≤ (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card ≤ 14`. -/
private theorem exists_overlap_pair_62 {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f) :
    ∃ (f2 : Fin 62 → Fin 62 → Fin 4) (u v : Fin 62),
      SymTriangleFree4 f2 ∧ u ≠ v ∧ f2 u v = 2 ∧
      degCol4 f2 3 u = 16 ∧ degCol4 f2 3 v = 16 ∧
      4 ≤ (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card ∧
      (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card ≤ 14 := by
  -- 1. Every vertex has at least one colour of degree 16 (`61 > 4 · 15`), so some colour `q_max`
  --    has degree 16 at `≥ 16` vertices (`62 > 4 · 15`).
  have h16_at_every : ∀ w : Fin 62,
      degCol4 f 0 w = 16 ∨ degCol4 f 1 w = 16 ∨ degCol4 f 2 w = 16 ∨ degCol4 f 3 w = 16 := by
    intro w
    have hs := sum_degCol4_eq_61 f w
    have h0 := degCol4_le_16 hf 0 w
    have h1 := degCol4_le_16 hf 1 w
    have h2 := degCol4_le_16 hf 2 w
    have h3 := degCol4_le_16 hf 3 w
    omega
  have hex_q : ∃ q : Fin 4,
      16 ≤ ((univ : Finset (Fin 62)).filter fun w => degCol4 f q w = 16).card := by
    by_contra hnone
    push Not at hnone
    have hc0 := hnone 0
    have hc1 := hnone 1
    have hc2 := hnone 2
    have hc3 := hnone 3
    let S (q : Fin 4) := (univ : Finset (Fin 62)).filter fun w => degCol4 f q w = 16
    have hcov : (univ : Finset (Fin 62)) ⊆ (S 0 ∪ S 1) ∪ (S 2 ∪ S 3) := by
      intro w _
      rcases h16_at_every w with h | h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have h62 : (univ : Finset (Fin 62)).card = 62 := by simp
    have hu1 := card_union_le (S 0 ∪ S 1) (S 2 ∪ S 3)
    have hu2 := card_union_le (S 0) (S 1)
    have hu3 := card_union_le (S 2) (S 3)
    have hle := card_le_card hcov
    dsimp only [S] at hle hu1 hu2 hu3
    omega
  obtain ⟨q_max, hq_max⟩ := hex_q
  let π1 : Equiv.Perm (Fin 4) := Equiv.swap q_max 3
  let f1 : Fin 62 → Fin 62 → Fin 4 := fun x y => π1 (f x y)
  have hf1 : SymTriangleFree4 f1 := symTriangleFree4_comp_colorPerm hf π1
  have hS3 : 16 ≤ ((univ : Finset (Fin 62)).filter fun w => degCol4 f1 3 w = 16).card := by
    have heq : ((univ : Finset (Fin 62)).filter fun w => degCol4 f1 3 w = 16) =
        ((univ : Finset (Fin 62)).filter fun w => degCol4 f q_max w = 16) := by
      have hπ : π1 q_max = 3 := Equiv.swap_apply_left q_max 3
      have hdeg : ∀ w, degCol4 f1 3 w = degCol4 f q_max w := fun w => by
        rw [← hπ]; exact degCol4_comp_colorPerm f π1 q_max w
      simp only [hdeg]
    rw [heq]; exact hq_max
  obtain ⟨U, hU_sub, hU_card⟩ := exists_subset_card_eq hS3
  have hU_deg : ∀ u ∈ U, degCol4 f1 3 u = 16 := fun u hu => (mem_filter.mp (hU_sub hu)).2
  -- 2. Double-count `|nbhd4 f1 3 u ∩ nbhd4 f1 3 v|` over ordered pairs `u ≠ v` in `U`.
  let c : Fin 62 → ℕ := fun z => (U.filter fun u => z ∈ nbhd4 f1 3 u).card
  have hsum_c : ∑ z : Fin 62, c z = 256 := by
    simp only [c, card_filter]
    rw [sum_comm]
    have h1 : ∀ u ∈ U, (∑ z : Fin 62, if z ∈ nbhd4 f1 3 u then 1 else 0) = 16 := by
      intro u hu
      rw [← card_filter]
      have hf_eq : ((univ : Finset (Fin 62)).filter fun z => z ∈ nbhd4 f1 3 u) = nbhd4 f1 3 u := by
        ext z; simp
      rw [hf_eq]; exact hU_deg u hu
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, hU_card]
  have hsum_pairs :
      ∑ z : Fin 62, c z * (c z - 1) =
        ∑ u ∈ U, ∑ v ∈ U.erase u, (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card := by
    have hpt : ∀ z : Fin 62,
        c z * (c z - 1) =
          ∑ u ∈ U, ∑ v ∈ U.erase u, (if z ∈ nbhd4 f1 3 u ∧ z ∈ nbhd4 f1 3 v then 1 else 0) := by
      intro z
      let Sz := U.filter fun u => z ∈ nbhd4 f1 3 u
      have houter :
          (∑ u ∈ U, ∑ v ∈ U.erase u, (if z ∈ nbhd4 f1 3 u ∧ z ∈ nbhd4 f1 3 v then 1 else 0)) =
          ∑ u ∈ Sz, (Sz.erase u).card := by
        rw [← sum_filter_of_ne (s := U) (p := fun u => z ∈ nbhd4 f1 3 u)
          (f := fun u => ∑ v ∈ U.erase u, if z ∈ nbhd4 f1 3 u ∧ z ∈ nbhd4 f1 3 v then 1 else 0)]
        · refine sum_congr rfl fun u hu => ?_
          have hzu : z ∈ nbhd4 f1 3 u := (mem_filter.mp hu).2
          simp only [hzu, true_and, ← card_filter]
          exact congrArg Finset.card (by ext v; simp [Sz, mem_erase, mem_filter, and_assoc])
        · intro u _ hne
          by_contra hnot
          exact hne (sum_eq_zero fun v _ => by simp [hnot])
      rw [houter]
      have hinner : ∀ u ∈ Sz, (Sz.erase u).card = c z - 1 := fun u hu => card_erase_of_mem hu
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
    rw [sum_congr rfl (fun z _ => hpt z), sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter]
    exact congrArg Finset.card (by ext z; simp)
  have hquad : ∀ n : ℕ, 8 * n ≤ n * (n - 1) + 20 := by
    intro n
    rcases le_or_gt n 4 with h | h
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      rw [show m + 5 - 1 = m + 4 by omega]
      have hmul : (m + 5) * (m + 4) = m * m + 9 * m + 20 := by ring
      have h0 : 0 ≤ m * m := Nat.zero_le _
      omega
  have hge808 : 808 ≤ ∑ u ∈ U, ∑ v ∈ U.erase u, (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card := by
    have hle := sum_le_sum (s := (univ : Finset (Fin 62))) (fun z _ => hquad (c z))
    rw [← mul_sum, hsum_c, sum_add_distrib, hsum_pairs, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul] at hle
    omega
  have hex_uv : ∃ u ∈ U, ∃ v ∈ U.erase u, 4 ≤ (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card := by
    by_contra hle3
    push Not at hle3
    have hub : ∑ u ∈ U, ∑ v ∈ U.erase u, (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card ≤ 720 := by
      have h1 : ∀ u ∈ U, ∑ v ∈ U.erase u, (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card ≤ 45 := by
        intro u hu
        calc ∑ v ∈ U.erase u, (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card
            ≤ ∑ _v ∈ U.erase u, 3 := sum_le_sum (fun v hv => by have := hle3 u hu v hv; omega)
          _ = (U.erase u).card * 3 := by rw [sum_const, smul_eq_mul]
          _ = 45 := by rw [card_erase_of_mem hu, hU_card]
      calc ∑ u ∈ U, ∑ v ∈ U.erase u, (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card
          ≤ ∑ _u ∈ U, 45 := sum_le_sum h1
        _ = U.card * 45 := by rw [sum_const, smul_eq_mul]
        _ = 720 := by rw [hU_card]
    omega
  obtain ⟨u, huU, v, hvU, hk4⟩ := hex_uv
  have huv : u ≠ v := (ne_of_mem_erase hvU).symm
  have hvU' : v ∈ U := mem_of_mem_erase hvU
  -- 3. `f1 u v ≠ 3`, so we can permute `{0, 1, 2}` to set `f2 u v = 2` while fixing colour `3`.
  have hfuv_ne3 : f1 u v ≠ 3 := by
    intro h3
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (nbhd4 f1 3 u ∩ nbhd4 f1 3 v).card by omega)
    obtain ⟨hzu, hzv⟩ := mem_inter.mp hz
    obtain ⟨_, h1, hq1⟩ := mem_filter.mp hzu
    obtain ⟨_, h2, hq2⟩ := mem_filter.mp hzv
    exact hf1.2 u v z huv h2.symm h1.symm ⟨h3.trans hq2.symm, h3.trans hq1.symm⟩
  let π2 : Equiv.Perm (Fin 4) := Equiv.swap (f1 u v) 2
  have hπ2_3 : π2 3 = 3 := Equiv.swap_apply_of_ne_of_ne hfuv_ne3.symm (by decide)
  let f2 : Fin 62 → Fin 62 → Fin 4 := fun x y => π2 (f1 x y)
  have hf2 : SymTriangleFree4 f2 := symTriangleFree4_comp_colorPerm hf1 π2
  have hf2_uv : f2 u v = 2 := Equiv.swap_apply_left (f1 u v) 2
  have hnb3 : ∀ w : Fin 62, nbhd4 f2 3 w = nbhd4 f1 3 w := by
    intro w
    have := nbhd4_comp_colorPerm f1 π2 3 w
    rwa [hπ2_3] at this
  have hdu2 : degCol4 f2 3 u = 16 := by unfold degCol4; rw [hnb3 u]; exact hU_deg u huU
  have hdv2 : degCol4 f2 3 v = 16 := by unfold degCol4; rw [hnb3 v]; exact hU_deg v hvU'
  have hk4' : 4 ≤ (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card := by rw [hnb3 u, hnb3 v]; exact hk4
  -- 4. Upper bound `|nbhd4 f2 3 u ∩ nbhd4 f2 3 v| ≤ 14` via `subdeg_nbhd4_le_5` (`R_2(3) = 6`).
  have hk14 : (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card ≤ 14 := by
    by_contra hgt14
    push Not at hgt14
    have hdeg2_u : 13 ≤ (nbhd4 f2 2 u).card := by
      have hs := sum_degCol4_eq_61 f2 u
      have hd0 := degCol4_le_16 hf2 0 u
      have hd1 := degCol4_le_16 hf2 1 u
      have hd3 := degCol4_le_16 hf2 3 u
      unfold degCol4 at hs hd0 hd1 hd3
      omega
    have hv_in2 : v ∈ nbhd4 f2 2 u := mem_filter.mpr ⟨mem_univ _, huv.symm, hf2_uv⟩
    let D := nbhd4 f2 3 v \ (nbhd4 f2 3 u ∩ nbhd4 f2 3 v)
    have hD_le1 : D.card ≤ 1 := by
      show (nbhd4 f2 3 v \ (nbhd4 f2 3 u ∩ nbhd4 f2 3 v)).card ≤ 1
      rw [card_sdiff_of_subset inter_subset_right]
      have hcard_v : (nbhd4 f2 3 v).card = 16 := hdv2
      omega
    let A := ((nbhd4 f2 2 u).erase v) \ D
    have hA_ge11 : 11 ≤ A.card := by
      have hc_er : ((nbhd4 f2 2 u).erase v).card = (nbhd4 f2 2 u).card - 1 := card_erase_of_mem hv_in2
      have hsd := le_card_sdiff D ((nbhd4 f2 2 u).erase v)
      show 11 ≤ (((nbhd4 f2 2 u).erase v) \ D).card
      omega
    have hA_01 : ∀ z ∈ A, f2 v z = 0 ∨ f2 v z = 1 := by
      intro z hz
      obtain ⟨hz_er, hz_notD⟩ := mem_sdiff.mp hz
      obtain ⟨hzv, hz2u⟩ := mem_erase.mp hz_er
      obtain ⟨_, hzu, hfuz2⟩ := mem_filter.mp hz2u
      have hfvz_ne2 : f2 v z ≠ 2 := fun h2 =>
        hf2.2 u v z huv hzv.symm hzu.symm ⟨hf2_uv.trans h2.symm, hf2_uv.trans hfuz2.symm⟩
      have hz_not3u : z ∉ nbhd4 f2 3 u := by
        intro h3u; have := (mem_filter.mp h3u).2.2; rw [hfuz2] at this; revert this; decide
      have hfvz_ne3 : f2 v z ≠ 3 := by
        intro h3
        have hz3v : z ∈ nbhd4 f2 3 v := mem_filter.mpr ⟨mem_univ _, hzv, h3⟩
        exact hz_notD (mem_sdiff.mpr ⟨hz3v, fun hi => hz_not3u (mem_inter.mp hi).1⟩)
      generalize f2 v z = c at hfvz_ne2 hfvz_ne3
      fin_cases c <;> first | exact (hfvz_ne2 rfl).elim | exact (hfvz_ne3 rfl).elim | simp
    have hA_sub : A ⊆ ((nbhd4 f2 2 u).filter fun z => z ≠ v ∧ f2 v z = 0) ∪
        ((nbhd4 f2 2 u).filter fun z => z ≠ v ∧ f2 v z = 1) := by
      intro z hz
      obtain ⟨hz_er, _⟩ := mem_sdiff.mp hz
      obtain ⟨hzv, hz2u⟩ := mem_erase.mp hz_er
      rcases hA_01 z hz with h0 | h1
      · exact mem_union_left _ (mem_filter.mpr ⟨hz2u, hzv, h0⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hz2u, hzv, h1⟩)
    have hb0 := subdeg_nbhd4_le_5 hf2 2 u v hv_in2 0 (by decide)
    have hb1 := subdeg_nbhd4_le_5 hf2 2 u v hv_in2 1 (by decide)
    have hcard_u := (card_le_card hA_sub).trans (card_union_le _ _)
    omega
  exact ⟨f2, u, v, hf2, huv, hf2_uv, hdu2, hdv2, hk4', hk14⟩

/-! ### Step 3: Canonical symmetry reduction into `enumMode1Models` -/

private theorem dite_true' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : P) : @dite α P inst t e = t h := by
  cases inst with
  | isFalse hn => exact (hn h).elim
  | isTrue _ => rfl

private theorem dite_false' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : ¬ P) : @dite α P inst t e = e h := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact (h hp).elim

private theorem ite_true' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t e : α} (h : P) : @ite α P inst t e = t := by
  cases inst with
  | isFalse hn => exact (hn h).elim
  | isTrue _ => rfl

private theorem ite_false' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t e : α} (h : ¬ P) : @ite α P inst t e = e := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hp => exact (h hp).elim

private theorem ite_bool_true' {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if b = true then t else e) = t := by
  subst h; rfl

private theorem ite_bool_false' {α : Sort _} {b : Bool} {t e : α} (h : b = false) :
    (if b = true then t else e) = e := by
  subst h; rfl

private theorem compressCol3_val : ∀ c : Fin 4, c ≠ 3 → (compressCol 3 c).val = c.val := by
  decide

private def IsClebschParam (f : Fin 62 → Fin 62 → Fin 4) (w : Fin 62) (i : ℕ)
    (ψ : Fin 16 → Fin 62) : Prop :=
  (i = 0 ∨ i = 1) ∧
  Function.Injective ψ ∧
  (univ : Finset (Fin 16)).image ψ = nbhd4 f 3 w ∧
  (∀ x y : Fin 16, x ≠ y → (f (ψ x) (ψ y)).val = tmplCol (i == 1) x.val y.val)

private theorem IsClebschParam.mem_nbhd {f : Fin 62 → Fin 62 → Fin 4} {w : Fin 62} {i : ℕ}
    {ψ : Fin 16 → Fin 62} (hP : IsClebschParam f w i ψ) (x : Fin 16) :
    ψ x ∈ nbhd4 f 3 w := by
  rw [← hP.2.2.1]
  exact mem_image_of_mem ψ (mem_univ x)

private theorem exists_clebschParam {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    (w : Fin 62) (hdeg : degCol4 f 3 w = 16) :
    ∃ (i : ℕ) (ψ : Fin 16 → Fin 62), IsClebschParam f w i ψ := by
  have hcard : (nbhd4 f 3 w).card = 16 := hdeg
  let e : Fin 16 ↪o Fin 62 := (nbhd4 f 3 w).orderEmbOfFin hcard
  have hg := symTriangleFree3_of_nbhd4 hf 3 w e e.injective
    (fun j => orderEmbOfFin_mem _ hcard j)
  obtain ⟨σ, hcol⟩ := clebsch16_classification hg
  let ψ : Fin 16 → Fin 62 := fun x => e (σ.symm x)
  have hinj : Function.Injective ψ := e.injective.comp σ.symm.injective
  have himg : (univ : Finset (Fin 16)).image ψ = nbhd4 f 3 w := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      exact orderEmbOfFin_mem _ hcard (σ.symm x)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, hcard]
  have hne3 : ∀ x y : Fin 16, x ≠ y → f (ψ x) (ψ y) ≠ 3 := by
    intro x y hxy h3
    obtain ⟨_, h1, hq1⟩ := mem_filter.mp (orderEmbOfFin_mem _ hcard (σ.symm x))
    obtain ⟨_, h2, hq2⟩ := mem_filter.mp (orderEmbOfFin_mem _ hcard (σ.symm y))
    exact hf.2 w (ψ x) (ψ y) h1.symm (hinj.ne hxy) h2.symm
      ⟨hq1.trans h3.symm, hq1.trans hq2.symm⟩
  rcases hcol with hT | hU
  · refine ⟨0, ψ, Or.inl rfl, hinj, himg, fun x y hxy => ?_⟩
    change (f (ψ x) (ψ y)).val = tmplCol false x.val y.val
    rw [← compressCol3_val _ (hne3 x y hxy), tmplCol_spec false x y hxy]
    have h := hT (σ.symm x) (σ.symm y) (σ.symm.injective.ne hxy)
    simp only [Equiv.apply_symm_apply] at h
    exact congrArg Fin.val h
  · refine ⟨1, ψ, Or.inr rfl, hinj, himg, fun x y hxy => ?_⟩
    change (f (ψ x) (ψ y)).val = tmplCol true x.val y.val
    rw [← compressCol3_val _ (hne3 x y hxy), tmplCol_spec true x y hxy]
    have h := hU (σ.symm x) (σ.symm y) (σ.symm.injective.ne hxy)
    simp only [Equiv.apply_symm_apply] at h
    exact congrArg Fin.val h

private theorem IsClebschParam.comp_aut {f : Fin 62 → Fin 62 → Fin 4} {w : Fin 62} {i : ℕ}
    {ψ : Fin 16 → Fin 62} (hP : IsClebschParam f w i ψ) (α : Equiv.Perm (Fin 16))
    (hα : ∀ x y : Fin 16, x ≠ y →
      tmplCol (i == 1) (α x).val (α y).val = tmplCol (i == 1) x.val y.val) :
    IsClebschParam f w i (fun x => ψ (α.symm x)) := by
  have hinj' : Function.Injective (fun x => ψ (α.symm x)) := hP.2.1.comp α.symm.injective
  refine ⟨hP.1, hinj', ?_, fun x y hxy => ?_⟩
  · rw [← hP.2.2.1]
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, _, rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem ψ (mem_univ (α.symm x))
    · rw [card_image_of_injective _ hinj', card_image_of_injective _ hP.2.1]
  · rw [hP.2.2.2 (α.symm x) (α.symm y) (α.symm.injective.ne hxy),
        ← hα (α.symm x) (α.symm y) (α.symm.injective.ne hxy)]
    simp only [Equiv.apply_symm_apply]

private theorem permAt_lt16 (p i : ℕ) : permAt p i < 16 := by
  unfold permAt
  exact Nat.mod_lt _ (by decide)

private theorem testBit_foldl_or_shift (g : ℕ → ℕ) (y : ℕ) :
    ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a i => a ||| (1 <<< g i)) acc).testBit y = true →
      acc.testBit y = true ∨ ∃ i ∈ l, g i = y
  | [], _, h => Or.inl h
  | i :: is, acc, h => by
    rcases testBit_foldl_or_shift g y is (acc ||| (1 <<< g i)) h with hor | ⟨j, hj, hgj⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at hor
      rcases hor with ha | hs
      · exact Or.inl ha
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hs
        exact Or.inr ⟨i, List.mem_cons_self .., hs⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem i hj, hgj⟩

private noncomputable def permOfPacked (isU : Bool) (p : ℕ)
    (hv : isValidPackedAut isU p = true) : Equiv.Perm (Fin 16) := by
  unfold isValidPackedAut at hv
  simp only [kOr_eq, kShl_eq, Bool.and_eq_true, beq_iff_eq] at hv
  let fn : Fin 16 → Fin 16 := fun x => ⟨permAt p x.val, permAt_lt16 p x.val⟩
  refine Equiv.ofBijective fn ((Fintype.bijective_iff_surjective_and_card fn).mpr ⟨?_, rfl⟩)
  intro y
  have hbit : ((0xFFFF : ℕ).testBit y.val) = true := by fin_cases y <;> decide
  rw [← hv.1] at hbit
  rcases testBit_foldl_or_shift (permAt p) y.val (List.range 16) 0 hbit with h0 | ⟨i, hi, hpi⟩
  · simp at h0
  · exact ⟨⟨i, List.mem_range.mp hi⟩, Fin.ext hpi⟩

private theorem permOfPacked_val (isU : Bool) (p : ℕ) (hv : isValidPackedAut isU p = true)
    (x : Fin 16) : (permOfPacked isU p hv x).val = permAt p x.val := by
  unfold permOfPacked
  change (Equiv.ofBijective (fun z : Fin 16 => (⟨permAt p z.val, permAt_lt16 p z.val⟩ : Fin 16)) _ x).val = _
  rw [Equiv.ofBijective_apply]

private theorem permOfPacked_tmplCol (isU : Bool) (p : ℕ) (hv : isValidPackedAut isU p = true) :
    ∀ x y : Fin 16, x ≠ y →
      tmplCol isU (permOfPacked isU p hv x).val (permOfPacked isU p hv y).val =
        tmplCol isU x.val y.val := by
  intro x y hxy
  rw [permOfPacked_val, permOfPacked_val]
  unfold isValidPackedAut at hv
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  have hrow := hv.2 x.val x.isLt y.val y.isLt
  have hne : (x.val == y.val) = false := beq_eq_false_iff_ne.mpr (Fin.val_ne_of_ne hxy)
  rw [hne] at hrow
  simpa using hrow

private theorem applyPackedPermMask_high_clear (p mask : ℕ) :
    ∀ j : ℕ, 16 ≤ j → (applyPackedPermMask p mask).testBit j = false := by
  unfold applyPackedPermMask
  have hloop : ∀ (b rem acc : ℕ),
      (∀ j ≥ 16, acc.testBit j = false) →
      ∀ j ≥ 16, (applyPackedPermMask.loop p mask b rem acc).testBit j = false := by
    intro b rem
    induction rem generalizing b with
    | zero => intro acc hacc j hj; exact hacc j hj
    | succ r ih =>
      intro acc hacc j hj
      unfold applyPackedPermMask.loop
      simp only [kTestBit_eq, kOr_eq, kShl_eq]
      apply ih (b + 1)
      intro j' hj'
      by_cases hm : mask.testBit b = true
      · rw [ite_bool_true' hm, Nat.testBit_or, hacc j' hj', Bool.false_or,
            Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        have hlt := permAt_lt16 p b
        exact decide_eq_false (by omega)
      · have hmf : mask.testBit b = false := Bool.eq_false_iff.mpr hm
        rw [ite_bool_false' hmf]; exact hacc j' hj'
      exact hj
  exact hloop 0 16 0 (fun _ _ => Nat.zero_testBit _)

private theorem testBit_applyPackedPermMask (p mask : ℕ) (y : Fin 16) :
    ((applyPackedPermMask p mask).testBit y.val = true) ↔
      (∃ x : Fin 16, permAt p x.val = y.val ∧ mask.testBit x.val = true) := by
  unfold applyPackedPermMask
  have hloop : ∀ (b rem acc : ℕ), b + rem = 16 →
      ((applyPackedPermMask.loop p mask b rem acc).testBit y.val = true ↔
        (acc.testBit y.val = true ∨
         ∃ k : ℕ, b ≤ k ∧ k < b + rem ∧ permAt p k = y.val ∧ mask.testBit k = true)) := by
    intro b rem
    induction rem generalizing b with
    | zero =>
      intro acc _
      unfold applyPackedPermMask.loop
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, h1, h2, _⟩)
        · exact h
        · omega
    | succ r ih =>
      intro acc hsum
      unfold applyPackedPermMask.loop
      simp only [kTestBit_eq, kOr_eq, kShl_eq]
      rw [ih (b + 1) _ (by omega)]
      have hstep : (if mask.testBit b = true then acc ||| (1 <<< permAt p b) else acc).testBit y.val = true ↔
          (acc.testBit y.val = true ∨ (permAt p b = y.val ∧ mask.testBit b = true)) := by
        cases hm : mask.testBit b
        · simp
        · simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
      rw [hstep]
      constructor
      · rintro ((ha | ⟨hpb, hmb⟩) | ⟨k, hk1, hk2, hpk, hmk⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨b, le_rfl, by omega, hpb, hmb⟩
        · exact Or.inr ⟨k, by omega, by omega, hpk, hmk⟩
      · rintro (ha | ⟨k, hk1, hk2, hpk, hmk⟩)
        · exact Or.inl (Or.inl ha)
        · by_cases hkb : k = b
          · subst hkb; exact Or.inl (Or.inr ⟨hpk, hmk⟩)
          · exact Or.inr ⟨k, by omega, by omega, hpk, hmk⟩
  rw [hloop 0 16 0 rfl]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Nat.zero_le, true_and, Nat.zero_add]
  constructor
  · rintro ⟨k, hk16, hpk, hmk⟩; exact ⟨⟨k, hk16⟩, hpk, hmk⟩
  · rintro ⟨x, hpx, hmx⟩; exact ⟨x.val, x.isLt, hpx, hmx⟩

private def maskOfPred (P : Fin 16 → Bool) : ℕ :=
  let rec loop (b rem : ℕ) : ℕ :=
    match rem with
    | 0 => 0
    | r + 1 =>
      let rest := loop (b + 1) r
      if h : b < 16 then
        if P ⟨b, h⟩ then rest ||| (1 <<< b) else rest
      else rest
  loop 0 16

private theorem maskOfPred_high_clear (P : Fin 16 → Bool) :
    ∀ j : ℕ, 16 ≤ j → (maskOfPred P).testBit j = false := by
  unfold maskOfPred
  have hloop : ∀ (b rem : ℕ), ∀ j ≥ 16, (maskOfPred.loop P b rem).testBit j = false := by
    intro b rem
    induction rem generalizing b with
    | zero => intro j _; exact Nat.zero_testBit j
    | succ r ih =>
      intro j hj
      unfold maskOfPred.loop
      by_cases hb : b < 16
      · rw [dite_true' hb]
        cases hP : P ⟨b, hb⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (b + 1) j hj
        · simp only [↓reduceIte, Nat.testBit_or, ih (b + 1) j hj, Bool.false_or,
            Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          exact decide_eq_false (by omega)
      · rw [dite_false' hb]; exact ih (b + 1) j hj
  exact hloop 0 16

private theorem maskOfPred_testBit (P : Fin 16 → Bool) (x : Fin 16) :
    (maskOfPred P).testBit x.val = P x := by
  unfold maskOfPred
  have hloop : ∀ (b rem : ℕ), b + rem = 16 →
      (maskOfPred.loop P b rem).testBit x.val = (if b ≤ x.val then P x else false) := by
    intro b rem
    induction rem generalizing b with
    | zero =>
      intro hsum
      have : ¬ b ≤ x.val := by have := x.isLt; omega
      rw [ite_false' this]; exact Nat.zero_testBit _
    | succ r ih =>
      intro hsum
      have hb16 : b < 16 := by omega
      unfold maskOfPred.loop
      rw [dite_true' hb16]
      by_cases hbx : x.val = b
      · have hnot : ¬ (b + 1 ≤ x.val) := by omega
        have hle : b ≤ x.val := by omega
        have hx_eq : (⟨b, hb16⟩ : Fin 16) = x := Fin.ext hbx.symm
        rw [hx_eq, ite_true' hle]
        cases hPx : P x
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih (b + 1) (by omega), ite_false' hnot]
        · simp only [↓reduceIte, Nat.testBit_or, ih (b + 1) (by omega), ite_false' hnot,
            Bool.false_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          exact decide_eq_true hbx.symm
      · by_cases hle : b ≤ x.val
        · have hle1 : b + 1 ≤ x.val := by omega
          rw [ite_true' hle]
          cases hPb : P ⟨b, hb16⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih (b + 1) (by omega), ite_true' hle1]
          · simp only [↓reduceIte, Nat.testBit_or, ih (b + 1) (by omega), ite_true' hle1,
              Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false (Ne.symm hbx),
              Bool.or_false]
        · have hnot1 : ¬ (b + 1 ≤ x.val) := by omega
          rw [ite_false' hle]
          cases hPb : P ⟨b, hb16⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih (b + 1) (by omega), ite_false' hnot1]
          · simp only [↓reduceIte, Nat.testBit_or, ih (b + 1) (by omega), ite_false' hnot1,
              Bool.false_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            exact decide_eq_false (Ne.symm hbx)
  rw [hloop 0 16 rfl, ite_true' (Nat.zero_le _)]

private theorem lt_65536_of_high_clear {m : ℕ} (hhigh : ∀ j ≥ 16, m.testBit j = false) :
    m < 2 ^ 16 := by
  have hmod : m % 2 ^ 16 = m := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < 16
    · simp [hj]
    · simp [hj, hhigh j (by omega)]
  rw [← hmod]
  exact Nat.mod_lt m (by decide)

private theorem applyPackedPermMask_maskOfPred (isU : Bool) (p : ℕ)
    (hv : isValidPackedAut isU p = true) (P : Fin 16 → Bool) :
    let α := permOfPacked isU p hv
    applyPackedPermMask p (maskOfPred P) = maskOfPred (fun y => P (α.symm y)) := by
  intro α
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 16
  · let y : Fin 16 := ⟨j, hj⟩
    change (applyPackedPermMask p (maskOfPred P)).testBit y.val =
      (maskOfPred (fun z => P (α.symm z))).testBit y.val
    rw [maskOfPred_testBit]
    apply Bool.eq_iff_iff.mpr
    rw [testBit_applyPackedPermMask]
    constructor
    · rintro ⟨x, hpx, hbit⟩
      rw [maskOfPred_testBit] at hbit
      have hαx : α x = y := Fin.ext ((permOfPacked_val isU p hv x).trans hpx)
      rw [← hαx, Equiv.symm_apply_apply]
      exact hbit
    · intro hPy
      refine ⟨α.symm y, ?_, ?_⟩
      · rw [← permOfPacked_val isU p hv (α.symm y), Equiv.apply_symm_apply]
      · rw [maskOfPred_testBit]; exact hPy
  · rw [applyPackedPermMask_high_clear _ _ j (by omega),
        maskOfPred_high_clear _ j (by omega)]

private theorem testBit_ge_pow_lt_two_mul {e m : ℕ} (hle : 2 ^ e ≤ m) (hlt : m < 2 * 2 ^ e) :
    m.testBit e = true ∧ ∀ j : ℕ, e < j → m.testBit j = false := by
  have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
  have hdiv1 : m / 2 ^ e = 1 := by
    have heq : m = (m - 2 ^ e) + 1 * 2 ^ e := by omega
    conv_lhs => rw [heq]
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega)]
  refine ⟨?_, fun j hj => ?_⟩
  · unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, hdiv1]
    rfl
  · have hpow : 2 * 2 ^ e ≤ 2 ^ j := by
      have h1 : e + 1 ≤ j := by omega
      calc 2 * 2 ^ e = 2 ^ (e + 1) := by rw [Nat.pow_succ]; omega
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h1
    have hdiv0 : m / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow)
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow, hdiv0]
    rfl

private theorem or_shift5_split (d pref mid : ℕ)
    (hle : 2 ^ (d + 5) ≤ mid) (hlt : mid < 2 ^ (d + 1 + 5)) :
    ((pref ||| (1 <<< d)) <<< 5) ||| (mid &&& (2 ^ (d + 5) - 1)) = (pref <<< 5) ||| mid := by
  have hlt2 : mid < 2 * 2 ^ (d + 5) := by
    have : 2 ^ (d + 1 + 5) = 2 * 2 ^ (d + 5) := by
      rw [show d + 1 + 5 = (d + 5) + 1 by omega, Nat.pow_succ]; omega
    omega
  obtain ⟨hbit_e, hbit_gt⟩ := testBit_ge_pow_lt_two_mul hle hlt2
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.shiftLeft_eq 1 d, one_mul, Nat.testBit_two_pow]
  by_cases hj5 : j ≥ 5
  · simp only [hj5, decide_true, Bool.true_and]
    by_cases hje : j < d + 5
    · have hne : d ≠ j - 5 := by omega
      simp [hje, hne]
    · by_cases hjeq : j = d + 5
      · subst hjeq
        have heq_sub : d + 5 - 5 = d := by omega
        simp [heq_sub, hbit_e]
      · have hgt : d + 5 < j := by omega
        have hne : d ≠ j - 5 := by omega
        simp [hje, hne, hbit_gt j hgt]
  · simp only [hj5, decide_false, Bool.false_and, Bool.false_or]
    have hlt_e : j < d + 5 := by omega
    simp [hlt_e]

private theorem checkOrbitsLeaf_sound (isU : Bool) (bmpRoot : Tree11)
    (numAuts pref w0 w1 w2 w3 w4 w5 w6 w7 : ℕ)
    (hchk : checkOrbitsLeaf isU bmpRoot numAuts pref w0 w1 w2 w3 w4 w5 w6 w7 = true) :
    ∀ b < 32,
      let mask := (pref <<< 5) ||| b
      4 ≤ pop32 mask → pop32 mask ≤ 14 →
      ∃ aidx < numAuts,
        isCanonMask bmpRoot (applyPackedPermMask (getPackedAut isU aidx) mask) = true := by
  unfold checkOrbitsLeaf at hchk
  have hloop : ∀ (k rem : ℕ), k + rem = 32 →
      checkOrbitsLeaf.loop isU bmpRoot numAuts pref w0 w1 w2 w3 w4 w5 w6 w7 k rem = true →
      ∀ b : ℕ, k ≤ b → b < 32 →
        let mask := (pref <<< 5) ||| b
        4 ≤ pop32 mask → pop32 mask ≤ 14 →
        ∃ aidx < numAuts,
          isCanonMask bmpRoot (applyPackedPermMask (getPackedAut isU aidx) mask) = true := by
    intro k rem
    induction rem generalizing k with
    | zero => intro hsum _ b hk hb; omega
    | succ r ih =>
      intro hsum hl b hk hb
      show 4 ≤ pop32 ((pref <<< 5) ||| b) → pop32 ((pref <<< 5) ||| b) ≤ 14 → _
      intro h4 h14
      unfold checkOrbitsLeaf.loop at hl
      simp only [kOr_eq, kShl_eq] at hl
      rw [Bool.and_eq_true] at hl
      by_cases hbk : b = k
      · subst hbk
        have hcond : (4 <= pop32 ((pref <<< 5) ||| b) && pop32 ((pref <<< 5) ||| b) <= 14) = true := by
          simp [h4, h14]
        have hok := hl.1
        rw [ite_bool_true' hcond, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact ⟨witLeafByte w0 w1 w2 w3 w4 w5 w6 w7 b, hok.1, hok.2⟩
      · exact ih (k + 1) (by omega) hl.2 b (by omega) hb h4 h14
  exact fun b hb => hloop 0 32 rfl hchk b (Nat.zero_le _) hb

private theorem checkOrbitsWalk_sound (isU : Bool) (bmpRoot : Tree11) (numAuts : ℕ) :
    ∀ (d pref : ℕ) (wt : WitTree11),
      checkOrbitsWalk isU bmpRoot numAuts d pref wt = true →
      ∀ mid < 2 ^ (d + 5),
        let mask := (pref <<< 5) ||| mid
        4 ≤ pop32 mask → pop32 mask ≤ 14 →
        ∃ aidx < numAuts,
          isCanonMask bmpRoot (applyPackedPermMask (getPackedAut isU aidx) mask) = true := by
  intro d
  induction d with
  | zero =>
    intro pref wt hchk mid hmid
    cases wt with
    | leaf0 => exact checkOrbitsLeaf_sound isU bmpRoot numAuts pref 0 0 0 0 0 0 0 0 hchk mid hmid
    | leaf w0 w1 w2 w3 w4 w5 w6 w7 =>
      exact checkOrbitsLeaf_sound isU bmpRoot numAuts pref w0 w1 w2 w3 w4 w5 w6 w7 hchk mid hmid
    | node _ _ => simp [checkOrbitsWalk] at hchk
  | succ d ih =>
    intro pref wt hchk mid hmid
    show 4 ≤ pop32 ((pref <<< 5) ||| mid) → pop32 ((pref <<< 5) ||| mid) ≤ 14 → _
    intro h4 h14
    cases wt with
    | leaf0 => simp [checkOrbitsWalk] at hchk
    | leaf _ _ _ _ _ _ _ _ => simp [checkOrbitsWalk] at hchk
    | node wl wr =>
      unfold checkOrbitsWalk at hchk
      simp only [kOr_eq, kShl_eq] at hchk
      rw [Bool.and_eq_true] at hchk
      by_cases hlt : mid < 2 ^ (d + 5)
      · exact ih pref wl hchk.1 mid hlt h4 h14
      · have hle : 2 ^ (d + 5) ≤ mid := Nat.le_of_not_lt hlt
        let mid' := mid &&& (2 ^ (d + 5) - 1)
        have hmid' : mid' < 2 ^ (d + 5) := by
          dsimp [mid']
          rw [Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have heq := or_shift5_split d pref mid hle hmid
        rw [← heq] at h4 h14 ⊢
        exact ih (pref ||| (1 <<< d)) wr hchk.2 mid' hmid' h4 h14

/-- `treeShaped d t`: `t` is a perfect binary tree with all leaves at depth `d`. -/
private def treeShaped : ℕ → Tree11 → Bool
  | 0, .leaf _ => true
  | d + 1, .node l r => treeShaped d l && treeShaped d r
  | _, _ => false

private theorem canonBmp_shaped :
    ∀ isU : Bool, treeShaped 11 (if isU then u16CanonBmp else t16CanonBmp) = true := by
  decide +kernel

private theorem mem_vec16_set_cons {a : Vec16 (List (List ℕ))} {p i : ℕ} (hp : p < 16)
    (hi : i < 16) (L : List ℕ) {x : List ℕ} (hx : x ∈ a.get i) :
    x ∈ (a.set p (L :: a.get p)).get i := by
  by_cases hip : i = p
  · subst hip; rw [Vec16.get_set_same _ hp]; exact List.mem_cons_of_mem _ hx
  · rw [Vec16.get_set_ne _ hp hi hip]; exact hx

/-- The leaf loop of `collectCanonMasksByPop` only adds entries. -/
private theorem collect_loop_mono (pref w : ℕ) :
    ∀ (b rem : ℕ) (a : Vec16 (List (List ℕ))) (i : ℕ), i < 16 → ∀ x ∈ a.get i,
      x ∈ (collectCanonMasksByPop.walk.loop pref w b rem a).get i := by
  intro b rem
  induction rem generalizing b with
  | zero => intro a i _ x hx; exact hx
  | succ r ih =>
    intro a i hi x hx
    unfold collectCanonMasksByPop.walk.loop
    simp only [kTestBit_eq, kOr_eq, kShl_eq]
    refine ih (b + 1) _ i hi x ?_
    by_cases hw : w.testBit b = true
    · rw [ite_bool_true' hw]
      by_cases hc : (4 <= pop32 ((pref <<< 5) ||| b) && pop32 ((pref <<< 5) ||| b) <= 14) = true
      · rw [ite_bool_true' hc]
        have hp : pop32 ((pref <<< 5) ||| b) < 16 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; omega
        exact mem_vec16_set_cons hp hi _ hx
      · rw [ite_bool_false' (Bool.eq_false_iff.mpr hc)]; exact hx
    · rw [ite_bool_false' (Bool.eq_false_iff.mpr hw)]; exact hx

/-- The leaf loop of `collectCanonMasksByPop` adds every set bit whose mask has population
in `[4, 14]` to the list of its population. -/
private theorem collect_loop_adds (pref w mid : ℕ) (hw : w.testBit mid = true)
    (h4 : 4 ≤ pop32 ((pref <<< 5) ||| mid)) (h14 : pop32 ((pref <<< 5) ||| mid) ≤ 14) :
    ∀ (b rem : ℕ) (a : Vec16 (List (List ℕ))), b ≤ mid → mid < b + rem →
      listOfMask16 ((pref <<< 5) ||| mid) ∈
        (collectCanonMasksByPop.walk.loop pref w b rem a).get (pop32 ((pref <<< 5) ||| mid)) := by
  have hp : pop32 ((pref <<< 5) ||| mid) < 16 := by omega
  intro b rem
  induction rem generalizing b with
  | zero => intro a hb hlt; omega
  | succ r ih =>
    intro a hb hlt
    unfold collectCanonMasksByPop.walk.loop
    simp only [kTestBit_eq, kOr_eq, kShl_eq]
    by_cases hbm : mid = b
    · subst hbm
      refine collect_loop_mono pref w (mid + 1) r _ _ hp _ ?_
      have hc : (4 <= pop32 ((pref <<< 5) ||| mid) && pop32 ((pref <<< 5) ||| mid) <= 14) = true := by
        simp [h4, h14]
      rw [ite_bool_true' hw, ite_bool_true' hc, Vec16.get_set_same _ hp]
      exact List.mem_cons_self ..
    · exact ih (b + 1) _ (by omega) (by omega)

/-- The tree walk of `collectCanonMasksByPop` only adds entries. -/
private theorem collect_walk_mono :
    ∀ (d pref : ℕ) (t : Tree11) (acc : Vec16 (List (List ℕ))) (i : ℕ), i < 16 →
      ∀ x ∈ acc.get i, x ∈ (collectCanonMasksByPop.walk d pref t acc).get i := by
  intro d
  induction d with
  | zero =>
    intro pref t acc i hi x hx
    cases t with
    | leaf w => exact collect_loop_mono pref w 0 32 acc i hi x hx
    | node l r => exact hx
  | succ d ih =>
    intro pref t acc i hi x hx
    cases t with
    | leaf w => exact hx
    | node l r => exact ih _ r _ i hi x (ih pref l acc i hi x hx)

/-- Every mask marked canonical in a perfectly shaped bitmap tree, with population in `[4, 14]`,
is collected by the tree walk of `collectCanonMasksByPop`. -/
private theorem collect_walk_adds :
    ∀ (d pref : ℕ) (t : Tree11) (acc : Vec16 (List (List ℕ))),
      (∀ j < d, pref.testBit j = false) → treeShaped d t = true →
      ∀ mid < 2 ^ (d + 5),
        4 ≤ pop32 ((pref <<< 5) ||| mid) → pop32 ((pref <<< 5) ||| mid) ≤ 14 →
        (lookupTree11 t (d - 1) (((pref <<< 5) ||| mid) >>> 5)).testBit
            (((pref <<< 5) ||| mid) &&& 31) = true →
        listOfMask16 ((pref <<< 5) ||| mid) ∈
          (collectCanonMasksByPop.walk d pref t acc).get (pop32 ((pref <<< 5) ||| mid)) := by
  intro d
  induction d with
  | zero =>
    intro pref t acc _ hshape mid hmid h4 h14 hbit
    cases t with
    | node _ _ => simp [treeShaped] at hshape
    | leaf w =>
      dsimp [lookupTree11] at hbit
      have hlow : (((pref <<< 5) ||| mid) &&& 31) = mid := by
        apply Nat.eq_of_testBit_eq
        intro j
        have h31 : (31 : ℕ) = 2 ^ 5 - 1 := by decide
        rw [Nat.testBit_and, h31, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
            Nat.testBit_shiftLeft]
        by_cases hj5 : j < 5
        · have hnot : ¬ (j ≥ 5) := by omega
          simp [hj5, hnot]
        · have hdiv0 : mid / 2 ^ j = 0 :=
            Nat.div_eq_of_lt (lt_of_lt_of_le hmid (Nat.pow_le_pow_right (by decide) (by omega)))
          have hmf : mid.testBit j = false := by
            unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, hdiv0]; rfl
          simp [hj5, hmf]
      rw [hlow] at hbit
      have hm32 : mid < 32 := by simpa using hmid
      exact collect_loop_adds pref w mid hbit h4 h14 0 32 acc (Nat.zero_le _) (by omega)
  | succ d ih =>
    intro pref t acc hpref hshape mid hmid h4 h14 hbit
    cases t with
    | leaf _ => simp [treeShaped] at hshape
    | node l r =>
      simp only [treeShaped, Bool.and_eq_true] at hshape
      have hp : pop32 ((pref <<< 5) ||| mid) < 16 := by omega
      have hwalk : collectCanonMasksByPop.walk (d + 1) pref (.node l r) acc =
          collectCanonMasksByPop.walk d (pref ||| (1 <<< d)) r
            (collectCanonMasksByPop.walk d pref l acc) := rfl
      rw [hwalk]
      have hsub : d + 1 - 1 = d := by omega
      rw [hsub] at hbit
      unfold lookupTree11 at hbit
      simp only [kTestBit_eq] at hbit
      have htest_d : ((((pref <<< 5) ||| mid) >>> 5).testBit d) = mid.testBit (d + 5) := by
        rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hge : 5 + d ≥ 5 := by omega
        have hsub5 : 5 + d - 5 = d := by omega
        rw [decide_eq_true hge, Bool.true_and, hsub5, hpref d (by omega), Bool.false_or,
            Nat.add_comm 5 d]
      rw [htest_d] at hbit
      by_cases hlt : mid < 2 ^ (d + 5)
      · have hdiv0 : mid / 2 ^ (d + 5) = 0 := Nat.div_eq_of_lt hlt
        have hmf : mid.testBit (d + 5) = false := by
          unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, hdiv0]; rfl
        rw [ite_bool_false' hmf] at hbit
        exact collect_walk_mono d _ r _ _ hp _
          (ih pref l acc (fun j hj => hpref j (by omega)) hshape.1 mid hlt h4 h14 hbit)
      · have hle : 2 ^ (d + 5) ≤ mid := Nat.le_of_not_lt hlt
        have hlt2 : mid < 2 * 2 ^ (d + 5) := by
          have : 2 ^ (d + 1 + 5) = 2 * 2 ^ (d + 5) := by
            rw [show d + 1 + 5 = (d + 5) + 1 by omega, Nat.pow_succ]; omega
          omega
        have hmt : mid.testBit (d + 5) = true := (testBit_ge_pow_lt_two_mul hle hlt2).1
        rw [ite_bool_true' hmt] at hbit
        let mid' := mid &&& (2 ^ (d + 5) - 1)
        have hmid' : mid' < 2 ^ (d + 5) := by
          dsimp [mid']; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have heq := or_shift5_split d pref mid hle hmid
        have hpref' : ∀ j < d, (pref ||| (1 <<< d)).testBit j = false := by
          intro j hj
          rw [Nat.testBit_or, hpref j (by omega), Bool.false_or, Nat.shiftLeft_eq, one_mul,
              Nat.testBit_two_pow]
          exact decide_eq_false (by omega)
        rw [← heq] at h4 h14 hbit ⊢
        exact ih (pref ||| (1 <<< d)) r _ hpref' hshape.2 mid' hmid' h4 h14 hbit

/-- A canonical 16-bit mask with population in `[4, 14]` lies in the population list of
`collectCanonMasksByPop` for a perfectly shaped depth-11 bitmap tree. -/
private theorem mem_collectCanonMasksByPop (bmp : Tree11) (hshape : treeShaped 11 bmp = true)
    (mask : ℕ) (hmask : mask < 2 ^ 16) (h4 : 4 ≤ pop32 mask) (h14 : pop32 mask ≤ 14)
    (hcan : isCanonMask bmp mask = true) :
    listOfMask16 mask ∈ (collectCanonMasksByPop bmp).get (pop32 mask) := by
  have hp : pop32 mask < 16 := by omega
  have h0 : (0 <<< 5) ||| mask = mask := by simp
  have hw := collect_walk_adds 11 0 bmp (Vec16.replicate []) (fun _ _ => Nat.zero_testBit _)
    hshape mask (by simpa using hmask) (by rw [h0]; exact h4) (by rw [h0]; exact h14)
    (by rw [h0]; exact hcan)
  rw [h0] at hw
  have hget : ∀ k < 16, (collectCanonMasksByPop bmp).get k =
      ((collectCanonMasksByPop.walk 11 0 bmp (Vec16.replicate [])).get k).reverse := by
    intro k hk
    interval_cases k <;> rfl
  rw [hget _ hp, List.mem_reverse]
  exact hw

private theorem card_filter_range_eq_length (p : ℕ → Bool) :
    ∀ n : ℕ, ((Finset.range n).filter (fun j => p j = true)).card = ((List.range n).filter p).length
  | 0 => rfl
  | n + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.filter_append]
    cases h : p n <;> simp [h, card_filter_range_eq_length p n]

private theorem lexLeList_refl : ∀ xs : List ℕ, lexLeList xs xs = true
  | [] => rfl
  | x :: xs => by unfold lexLeList; simp [lexLeList_refl xs]

private theorem lexLeList_total : ∀ xs ys : List ℕ,
    lexLeList xs ys = true ∨ lexLeList ys xs = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | x :: xs, y :: ys => by
    unfold lexLeList
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact Or.inl (by simp [hlt])
    · simpa using lexLeList_total xs ys
    · exact Or.inr (by simp [hgt])

private theorem lexLeList_trans : ∀ {xs ys zs : List ℕ},
    lexLeList xs ys = true → lexLeList ys zs = true → lexLeList xs zs = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [lexLeList] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [lexLeList] at h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    unfold lexLeList at h1 h2 ⊢
    by_cases hxy : x < y
    · rw [ite_true' hxy] at h1
      by_cases hyz : y < z
      · rw [ite_true' (lt_trans hxy hyz)]
      · rw [ite_false' hyz] at h2
        by_cases hzy : z < y
        · rw [ite_true' hzy] at h2; contradiction
        · have hyz_eq : y = z := by omega
          subst hyz_eq; rw [ite_true' hxy]
    · rw [ite_false' hxy] at h1
      by_cases hyx : y < x
      · rw [ite_true' hyx] at h1; contradiction
      · rw [ite_false' hyx] at h1
        have hxy_eq : x = y := by omega
        subst hxy_eq
        by_cases hxz : x < z
        · rw [ite_true' hxz]
        · rw [ite_false' hxz] at h2 ⊢
          by_cases hzx : z < x
          · rw [ite_true' hzx] at h2; contradiction
          · rw [ite_false' hzx] at h2 ⊢
            exact lexLeList_trans h1 h2

private theorem exists_lexMin_map {α : Type _} (g : α → List ℕ) :
    ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, lexLeList (g x) (g y) = true
  | [], h => (h rfl).elim
  | [a], _ => ⟨a, List.mem_singleton_self a, fun y hy => by
      rw [List.mem_singleton.mp hy]; exact lexLeList_refl _⟩
  | a :: b :: tl, _ => by
    obtain ⟨m, hm_mem, hm_le⟩ := exists_lexMin_map g (List.cons_ne_nil b tl)
    by_cases ham : lexLeList (g a) (g m) = true
    · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact lexLeList_refl _
      · exact lexLeList_trans ham (hm_le y hrest)
    · have hma : lexLeList (g m) (g a) = true := by
        rcases lexLeList_total (g a) (g m) with h | h
        · exact (ham h).elim
        · exact h
      refine ⟨m, List.mem_cons_of_mem a hm_mem, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact hma
      · exact hm_le y hrest

private theorem stab0_comp_permAt :
    ∀ (isU : Bool),
      let st := if isU then u16Stab0 else t16Stab0
      ∀ p1 ∈ st, ∀ p2 ∈ st, ∀ x ∈ List.range 16,
        permAt (compPackedPerm p1 p2) x = permAt p1 (permAt p2 x) := by
  decide +kernel

private noncomputable def invParam (ψ : Fin 16 → Fin 62) (z : Fin 62) : Fin 16 :=
  if h : ∃ y : Fin 16, ψ y = z then Classical.choose h else 0

private theorem apply_invParam {f : Fin 62 → Fin 62 → Fin 4} {w : Fin 62} {i : ℕ}
    {ψ : Fin 16 → Fin 62} (hP : IsClebschParam f w i ψ) {z : Fin 62} (hz : z ∈ nbhd4 f 3 w) :
    ψ (invParam ψ z) = z := by
  rw [← hP.2.2.1] at hz
  obtain ⟨y, _, hy⟩ := mem_image.mp hz
  have hex : ∃ y' : Fin 16, ψ y' = z := ⟨y, hy⟩
  unfold invParam
  rw [dite_true' hex]
  exact Classical.choose_spec hex

private theorem invParam_apply {ψ : Fin 16 → Fin 62} (hinj : Function.Injective ψ) (y : Fin 16) :
    invParam ψ (ψ y) = y := by
  have hex : ∃ y' : Fin 16, ψ y' = ψ y := ⟨y, rfl⟩
  unfold invParam
  rw [dite_true' hex]
  exact hinj (Classical.choose_spec hex)

private theorem mem_enumAvForAu {iu iv : ℕ} {au av : List ℕ}
    (hlen : au.length = av.length)
    (hau_ne : au ≠ [])
    (hau_nd : au.Nodup)
    (hav_nd : av.Nodup)
    (hav_lt : ∀ b ∈ av, b < 16)
    (hav_head : av.head? = some 0)
    (hlex : isLexMinStab0 (iv == 1) av = true)
    (hcol : ∀ p1 ∈ au.zip av, ∀ p2 ∈ au.zip av, p1.1 ≠ p2.1 →
      tmplCol (iu == 1) p1.1 p2.1 = tmplCol (iv == 1) p1.2 p2.2) :
    av ∈ enumAvForAu iu iv au := by
  cases au with
  | nil => exact (hau_ne rfl).elim
  | cons u0 urest =>
    cases av with
    | nil => simp at hlen
    | cons v0 vrest =>
      simp only [List.head?_cons, Option.some.injEq] at hav_head
      subst hav_head
      unfold enumAvForAu
      have hbt : ∀ (remAu remAv placedU placedV : List ℕ) (usedMask : ℕ),
          remAu.length = remAv.length →
          placedU.length = placedV.length →
          0 ∈ placedV →
          (∀ tv < 16, usedMask.testBit tv = true ↔ tv ∈ placedV) →
          (placedU.reverse ++ remAu).Nodup →
          (placedV.reverse ++ remAv).Nodup →
          (∀ b ∈ remAv, b < 16) →
          isLexMinStab0 (iv == 1) (placedV.reverse ++ remAv) = true →
          (∀ p1 ∈ (placedU.reverse.zip placedV.reverse) ++ (remAu.zip remAv),
           ∀ p2 ∈ (placedU.reverse.zip placedV.reverse) ++ (remAu.zip remAv),
            p1.1 ≠ p2.1 → tmplCol (iu == 1) p1.1 p2.1 = tmplCol (iv == 1) p1.2 p2.2) →
          (placedV.reverse ++ remAv) ∈ enumAvForAu.bt iu iv remAu placedU placedV usedMask := by
        intro remAu
        induction remAu with
        | nil =>
          intro remAv placedU placedV usedMask hrl _ _ _ _ _ _ hlm _
          cases remAv with
          | nil =>
            simp only [List.append_nil] at hlm ⊢
            unfold enumAvForAu.bt
            rw [ite_bool_true' hlm]
            exact List.mem_singleton_self _
          | cons _ _ => simp at hrl
        | cons ux uxs ih =>
          intro remAv placedU placedV usedMask hrl hpl h0in hmask hndU hndV hltV hlm hcolPair
          cases remAv with
          | nil => simp at hrl
          | cons tv tvs =>
            unfold enumAvForAu.bt
            simp only [kTestBit_eq, kOr_eq, kShl_eq]
            rw [List.mem_flatMap]
            have htv16 : tv < 16 := hltV tv (List.mem_cons_self ..)
            refine ⟨tv, List.mem_range.mpr htv16, ?_⟩
            have hdisjV : ∀ x ∈ placedV.reverse, x ∉ tv :: tvs :=
              fun x hx hmem => (List.nodup_append.mp hndV).2.2 x hx x hmem rfl
            have htv_notin : tv ∉ placedV := by
              intro hin
              exact hdisjV tv (List.mem_reverse.mpr hin) (List.mem_cons_self ..)
            have htv_ne0 : (tv == 0) = false :=
              beq_eq_false_iff_ne.mpr (fun h0 => htv_notin (h0 ▸ h0in))
            have htv_unseen : usedMask.testBit tv = false :=
              Bool.eq_false_iff.mpr (fun ht => htv_notin ((hmask tv htv16).mp ht))
            have hguard : (tv == 0 || usedMask.testBit tv) = false := by
              rw [htv_ne0, htv_unseen]; rfl
            rw [ite_bool_false' hguard]
            have hdisjU : ∀ x ∈ placedU.reverse, x ∉ ux :: uxs :=
              fun x hx hmem => (List.nodup_append.mp hndU).2.2 x hx x hmem rfl
            have hzip_rev : ∀ p ∈ placedU.zip placedV, p ∈ placedU.reverse.zip placedV.reverse := by
              intro p hp
              have hrz : (placedU.zip placedV).reverse = placedU.reverse.zip placedV.reverse :=
                List.reverse_zipWith hpl
              rw [← hrz]
              exact List.mem_reverse.mpr hp
            have hok : ((placedU.zip placedV).all fun (pu, pv) =>
                tmplCol (iu == 1) ux pu == tmplCol (iv == 1) tv pv) = true := by
              rw [List.all_eq_true]
              rintro ⟨pu, pv⟩ hp
              have hpr := hzip_rev (pu, pv) hp
              have hpu_in : pu ∈ placedU.reverse := (List.of_mem_zip hpr).1
              have hne_u : ux ≠ pu := fun heq => hdisjU pu hpu_in (heq ▸ List.mem_cons_self ..)
              have heq_c := hcolPair (ux, tv) (List.mem_append_right _ (List.mem_cons_self ..))
                (pu, pv) (List.mem_append_left _ hpr) hne_u
              exact beq_iff_eq.mpr heq_c
            rw [ite_bool_true' hok]
            have hrev_eq : (tv :: placedV).reverse ++ tvs = placedV.reverse ++ (tv :: tvs) := by
              simp [List.reverse_cons, List.append_assoc]
            rw [← hrev_eq]
            have hrev_u : (ux :: placedU).reverse ++ uxs = placedU.reverse ++ (ux :: uxs) := by
              simp [List.reverse_cons, List.append_assoc]
            have hzip_step : (ux :: placedU).reverse.zip (tv :: placedV).reverse ++ uxs.zip tvs =
                (placedU.reverse.zip placedV.reverse) ++ ((ux :: uxs).zip (tv :: tvs)) := by
              simp only [List.reverse_cons]
              rw [List.zip_append (by simp [hpl]), List.zip_cons_cons, List.zip_nil_right,
                  List.append_assoc]
              rfl
            refine ih tvs (ux :: placedU) (tv :: placedV) (usedMask ||| (1 <<< tv))
              (by simp at hrl; exact hrl) (by simp [hpl]) (List.mem_cons_of_mem tv h0in)
              (fun w hw16 => ?_) (by rw [hrev_u]; exact hndU) (by rw [hrev_eq]; exact hndV)
              (fun b hb => hltV b (List.mem_cons_of_mem tv hb))
              (by rw [hrev_eq]; exact hlm)
              (by rw [hzip_step]; exact hcolPair)
            rw [Nat.testBit_or, Bool.or_eq_true, hmask w hw16,
                Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_cons]
            exact or_comm.trans (or_congr_left eq_comm)
      change ([0].reverse ++ vrest) ∈ enumAvForAu.bt iu iv urest [u0] [0] 1
      refine hbt urest vrest [u0] [0] 1
        (by simp at hlen; exact hlen) rfl (List.mem_singleton_self 0)
        (fun tv _ => ?_) (by simpa using hau_nd) (by simpa using hav_nd)
        (fun b hb => hav_lt b (List.mem_cons_of_mem 0 hb))
        (by simpa using hlex) (by simpa using hcol)
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]
      exact ⟨fun h => h.symm, fun h => h.symm⟩

/-! ### Step 3D: Model inverse tables and `initModelDom` satisfaction -/

private def buildInvVec (mp : Vec16 ℕ) : Vec32 ℕ :=
  (List.range 16).foldl (fun acc x => acc.set (mp.get x) x) (Vec32.replicate 0)

private def checkModelWF (m : ModelSpec) : Bool :=
  let V := 34 - m.k
  let (mu0, iau) := fillOverlapMap m.au 0 (Vec16.replicate 0) 0
  let (mv0, iav) := fillOverlapMap m.av 0 (Vec16.replicate 0) 0
  let mu := fillPrivateMap 0 16 (2 + m.k) iau mu0
  let mv := fillPrivateMap 0 16 18 iav mv0
  let invU := buildInvVec mu
  let invV := buildInvVec mv
  (4 <= m.k && m.k <= 14) &&
  (m.au.length == m.k && m.av.length == m.k) &&
  ((List.range 16).all fun x =>
    let w := mu.get x
    2 <= w && w < 18 && invU.get w == x &&
    decide (w < 2 + m.k) == iau.testBit x &&
    decide (x ∈ m.au) == iau.testBit x) &&
  ((List.range 16).all fun y =>
    let w := mv.get y
    ((2 <= w && w < 2 + m.k) || (18 <= w && w < V)) && invV.get w == y &&
    decide (w < 2 + m.k) == iav.testBit y &&
    decide (y ∈ m.av) == iav.testBit y) &&
  ((List.range m.k).all fun idx =>
    let w := 2 + idx
    invU.get w < 16 && invV.get w < 16 &&
    mu.get (invU.get w) == w && mv.get (invV.get w) == w &&
    m.au.getD idx 99 == invU.get w && m.av.getD idx 99 == invV.get w) &&
  ((List.range (16 - m.k)).all fun d =>
    let w := 2 + m.k + d
    invU.get w < 16 && mu.get (invU.get w) == w && !iau.testBit (invU.get w)) &&
  ((List.range (16 - m.k)).all fun d =>
    let w := 18 + d
    invV.get w < 16 && mv.get (invV.get w) == w && !iav.testBit (invV.get w))

/-! Each shard is checked chunk by chunk (the generator's `modelsShardN_cI` lists), one
`decide +kernel` per chunk, at most ten chunks per theorem. A single `decide +kernel` over the
1929 models of `modelsShard3` exceeds the 16 GB memory cap, and the kernel's allocations count
towards the heartbeat limit of the enclosing theorem. -/

private theorem shard0_wf_0 :
    modelsShard0_c0.all checkModelWF = true ∧
    modelsShard0_c1.all checkModelWF = true ∧
    modelsShard0_c2.all checkModelWF = true ∧
    modelsShard0_c3.all checkModelWF = true ∧
    modelsShard0_c4.all checkModelWF = true ∧
    modelsShard0_c5.all checkModelWF = true ∧
    modelsShard0_c6.all checkModelWF = true ∧
    modelsShard0_c7.all checkModelWF = true ∧
    modelsShard0_c8.all checkModelWF = true ∧
    modelsShard0_c9.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard0_wf_1 :
    modelsShard0_c10.all checkModelWF = true ∧
    modelsShard0_c11.all checkModelWF = true ∧
    modelsShard0_c12.all checkModelWF = true ∧
    modelsShard0_c13.all checkModelWF = true ∧
    modelsShard0_c14.all checkModelWF = true ∧
    modelsShard0_c15.all checkModelWF = true ∧
    modelsShard0_c16.all checkModelWF = true ∧
    modelsShard0_c17.all checkModelWF = true ∧
    modelsShard0_c18.all checkModelWF = true ∧
    modelsShard0_c19.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard0_wf_2 :
    modelsShard0_c20.all checkModelWF = true ∧
    modelsShard0_c21.all checkModelWF = true ∧
    modelsShard0_c22.all checkModelWF = true ∧
    modelsShard0_c23.all checkModelWF = true ∧
    modelsShard0_c24.all checkModelWF = true ∧
    modelsShard0_c25.all checkModelWF = true ∧
    modelsShard0_c26.all checkModelWF = true ∧
    modelsShard0_c27.all checkModelWF = true ∧
    modelsShard0_c28.all checkModelWF = true ∧
    modelsShard0_c29.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard0_wf_3 :
    modelsShard0_c30.all checkModelWF = true ∧
    modelsShard0_c31.all checkModelWF = true ∧
    modelsShard0_c32.all checkModelWF = true ∧
    modelsShard0_c33.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard0_wf : modelsShard0.all checkModelWF = true := by
  simp only [modelsShard0, List.all_append, Bool.and_self,
    shard0_wf_0, shard0_wf_1, shard0_wf_2, shard0_wf_3]

private theorem shard1_wf_0 :
    modelsShard1_c0.all checkModelWF = true ∧
    modelsShard1_c1.all checkModelWF = true ∧
    modelsShard1_c2.all checkModelWF = true ∧
    modelsShard1_c3.all checkModelWF = true ∧
    modelsShard1_c4.all checkModelWF = true ∧
    modelsShard1_c5.all checkModelWF = true ∧
    modelsShard1_c6.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard1_wf : modelsShard1.all checkModelWF = true := by
  simp only [modelsShard1, List.all_append, Bool.and_self,
    shard1_wf_0]

private theorem shard2_wf_0 :
    modelsShard2_c0.all checkModelWF = true ∧
    modelsShard2_c1.all checkModelWF = true ∧
    modelsShard2_c2.all checkModelWF = true ∧
    modelsShard2_c3.all checkModelWF = true ∧
    modelsShard2_c4.all checkModelWF = true ∧
    modelsShard2_c5.all checkModelWF = true ∧
    modelsShard2_c6.all checkModelWF = true ∧
    modelsShard2_c7.all checkModelWF = true ∧
    modelsShard2_c8.all checkModelWF = true ∧
    modelsShard2_c9.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard2_wf_1 :
    modelsShard2_c10.all checkModelWF = true ∧
    modelsShard2_c11.all checkModelWF = true ∧
    modelsShard2_c12.all checkModelWF = true ∧
    modelsShard2_c13.all checkModelWF = true ∧
    modelsShard2_c14.all checkModelWF = true ∧
    modelsShard2_c15.all checkModelWF = true ∧
    modelsShard2_c16.all checkModelWF = true ∧
    modelsShard2_c17.all checkModelWF = true ∧
    modelsShard2_c18.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard2_wf : modelsShard2.all checkModelWF = true := by
  simp only [modelsShard2, List.all_append, Bool.and_self,
    shard2_wf_0, shard2_wf_1]

private theorem shard3_wf_0 :
    modelsShard3_c0.all checkModelWF = true ∧
    modelsShard3_c1.all checkModelWF = true ∧
    modelsShard3_c2.all checkModelWF = true ∧
    modelsShard3_c3.all checkModelWF = true ∧
    modelsShard3_c4.all checkModelWF = true ∧
    modelsShard3_c5.all checkModelWF = true ∧
    modelsShard3_c6.all checkModelWF = true ∧
    modelsShard3_c7.all checkModelWF = true ∧
    modelsShard3_c8.all checkModelWF = true ∧
    modelsShard3_c9.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf_1 :
    modelsShard3_c10.all checkModelWF = true ∧
    modelsShard3_c11.all checkModelWF = true ∧
    modelsShard3_c12.all checkModelWF = true ∧
    modelsShard3_c13.all checkModelWF = true ∧
    modelsShard3_c14.all checkModelWF = true ∧
    modelsShard3_c15.all checkModelWF = true ∧
    modelsShard3_c16.all checkModelWF = true ∧
    modelsShard3_c17.all checkModelWF = true ∧
    modelsShard3_c18.all checkModelWF = true ∧
    modelsShard3_c19.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf_2 :
    modelsShard3_c20.all checkModelWF = true ∧
    modelsShard3_c21.all checkModelWF = true ∧
    modelsShard3_c22.all checkModelWF = true ∧
    modelsShard3_c23.all checkModelWF = true ∧
    modelsShard3_c24.all checkModelWF = true ∧
    modelsShard3_c25.all checkModelWF = true ∧
    modelsShard3_c26.all checkModelWF = true ∧
    modelsShard3_c27.all checkModelWF = true ∧
    modelsShard3_c28.all checkModelWF = true ∧
    modelsShard3_c29.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf_3 :
    modelsShard3_c30.all checkModelWF = true ∧
    modelsShard3_c31.all checkModelWF = true ∧
    modelsShard3_c32.all checkModelWF = true ∧
    modelsShard3_c33.all checkModelWF = true ∧
    modelsShard3_c34.all checkModelWF = true ∧
    modelsShard3_c35.all checkModelWF = true ∧
    modelsShard3_c36.all checkModelWF = true ∧
    modelsShard3_c37.all checkModelWF = true ∧
    modelsShard3_c38.all checkModelWF = true ∧
    modelsShard3_c39.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf_4 :
    modelsShard3_c40.all checkModelWF = true ∧
    modelsShard3_c41.all checkModelWF = true ∧
    modelsShard3_c42.all checkModelWF = true ∧
    modelsShard3_c43.all checkModelWF = true ∧
    modelsShard3_c44.all checkModelWF = true ∧
    modelsShard3_c45.all checkModelWF = true ∧
    modelsShard3_c46.all checkModelWF = true ∧
    modelsShard3_c47.all checkModelWF = true ∧
    modelsShard3_c48.all checkModelWF = true ∧
    modelsShard3_c49.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf_5 :
    modelsShard3_c50.all checkModelWF = true ∧
    modelsShard3_c51.all checkModelWF = true ∧
    modelsShard3_c52.all checkModelWF = true ∧
    modelsShard3_c53.all checkModelWF = true ∧
    modelsShard3_c54.all checkModelWF = true ∧
    modelsShard3_c55.all checkModelWF = true ∧
    modelsShard3_c56.all checkModelWF = true ∧
    modelsShard3_c57.all checkModelWF = true ∧
    modelsShard3_c58.all checkModelWF = true ∧
    modelsShard3_c59.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf_6 :
    modelsShard3_c60.all checkModelWF = true ∧
    modelsShard3_c61.all checkModelWF = true ∧
    modelsShard3_c62.all checkModelWF = true ∧
    modelsShard3_c63.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard3_wf : modelsShard3.all checkModelWF = true := by
  simp only [modelsShard3, List.all_append, Bool.and_self,
    shard3_wf_0, shard3_wf_1, shard3_wf_2, shard3_wf_3, shard3_wf_4, shard3_wf_5, shard3_wf_6]

private theorem shard4_wf_0 :
    modelsShard4_c0.all checkModelWF = true ∧
    modelsShard4_c1.all checkModelWF = true ∧
    modelsShard4_c2.all checkModelWF = true ∧
    modelsShard4_c3.all checkModelWF = true ∧
    modelsShard4_c4.all checkModelWF = true ∧
    modelsShard4_c5.all checkModelWF = true ∧
    modelsShard4_c6.all checkModelWF = true ∧
    modelsShard4_c7.all checkModelWF = true ∧
    modelsShard4_c8.all checkModelWF = true ∧
    modelsShard4_c9.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard4_wf_1 :
    modelsShard4_c10.all checkModelWF = true ∧
    modelsShard4_c11.all checkModelWF = true ∧
    modelsShard4_c12.all checkModelWF = true ∧
    modelsShard4_c13.all checkModelWF = true ∧
    modelsShard4_c14.all checkModelWF = true ∧
    modelsShard4_c15.all checkModelWF = true ∧
    modelsShard4_c16.all checkModelWF = true ∧
    modelsShard4_c17.all checkModelWF = true ∧
    modelsShard4_c18.all checkModelWF = true ∧
    modelsShard4_c19.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard4_wf_2 :
    modelsShard4_c20.all checkModelWF = true ∧
    modelsShard4_c21.all checkModelWF = true ∧
    modelsShard4_c22.all checkModelWF = true ∧
    modelsShard4_c23.all checkModelWF = true ∧
    modelsShard4_c24.all checkModelWF = true ∧
    modelsShard4_c25.all checkModelWF = true ∧
    modelsShard4_c26.all checkModelWF = true ∧
    modelsShard4_c27.all checkModelWF = true ∧
    modelsShard4_c28.all checkModelWF = true ∧
    modelsShard4_c29.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard4_wf_3 :
    modelsShard4_c30.all checkModelWF = true ∧
    modelsShard4_c31.all checkModelWF = true ∧
    modelsShard4_c32.all checkModelWF = true ∧
    modelsShard4_c33.all checkModelWF = true ∧
    modelsShard4_c34.all checkModelWF = true ∧
    modelsShard4_c35.all checkModelWF = true ∧
    modelsShard4_c36.all checkModelWF = true ∧
    modelsShard4_c37.all checkModelWF = true ∧
    modelsShard4_c38.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard4_wf : modelsShard4.all checkModelWF = true := by
  simp only [modelsShard4, List.all_append, Bool.and_self,
    shard4_wf_0, shard4_wf_1, shard4_wf_2, shard4_wf_3]

private theorem shard5_wf_0 :
    modelsShard5_c0.all checkModelWF = true ∧
    modelsShard5_c1.all checkModelWF = true ∧
    modelsShard5_c2.all checkModelWF = true ∧
    modelsShard5_c3.all checkModelWF = true ∧
    modelsShard5_c4.all checkModelWF = true ∧
    modelsShard5_c5.all checkModelWF = true ∧
    modelsShard5_c6.all checkModelWF = true ∧
    modelsShard5_c7.all checkModelWF = true ∧
    modelsShard5_c8.all checkModelWF = true ∧
    modelsShard5_c9.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard5_wf_1 :
    modelsShard5_c10.all checkModelWF = true ∧
    modelsShard5_c11.all checkModelWF = true ∧
    modelsShard5_c12.all checkModelWF = true ∧
    modelsShard5_c13.all checkModelWF = true ∧
    modelsShard5_c14.all checkModelWF = true ∧
    modelsShard5_c15.all checkModelWF = true ∧
    modelsShard5_c16.all checkModelWF = true ∧
    modelsShard5_c17.all checkModelWF = true ∧
    modelsShard5_c18.all checkModelWF = true ∧
    modelsShard5_c19.all checkModelWF = true := by
  and_intros <;> decide +kernel

private theorem shard5_wf : modelsShard5.all checkModelWF = true := by
  simp only [modelsShard5, List.all_append, Bool.and_self,
    shard5_wf_0, shard5_wf_1]

private theorem checkModelWF_of_mem {m : ModelSpec} (hm : m ∈ enumMode1Models) :
    checkModelWF m = true := by
  rw [enumMode1Models_eq_shards] at hm
  simp only [List.mem_append] at hm
  rcases hm with ((((hm0 | hm1) | hm2) | hm3) | hm4) | hm5
  · exact List.all_eq_true.mp shard0_wf m hm0
  · exact List.all_eq_true.mp shard1_wf m hm1
  · exact List.all_eq_true.mp shard2_wf m hm2
  · exact List.all_eq_true.mp shard3_wf m hm3
  · exact List.all_eq_true.mp shard4_wf m hm4
  · exact List.all_eq_true.mp shard5_wf m hm5

private theorem allDom_satisfies (f : Fin 62 → Fin 62 → Fin 4) {V : ℕ} (hV : V ≤ 32)
    (emb : Fin V → Fin 62) :
    SatisfiesDom4 f V emb (Dom4.allDom V) := by
  have hbuild : ∀ (x rem : ℕ) (v : Vec32 ℕ), x + rem ≤ 32 →
      ∀ j < x + rem,
        (Dom4.allDom.buildVec ((1 <<< V) - 1) x rem v).get j =
          if x ≤ j then clearMask32 ((1 <<< V) - 1) (1 <<< j) else v.get j := by
    intro x rem
    induction rem generalizing x with
    | zero =>
      intro v _ j hj
      have hnot : ¬ x ≤ j := by omega
      rw [ite_false' hnot]; rfl
    | succ r ih =>
      intro v hsum j hj
      unfold Dom4.allDom.buildVec
      rw [ih (x + 1) _ (by omega) j (by omega)]
      by_cases hxj : j = x
      · subst hxj
        have hnot1 : ¬ (j + 1 ≤ j) := by omega
        rw [ite_false' hnot1, ite_true' le_rfl, Vec32.get_set_same _ (by omega)]
      · by_cases hle : x ≤ j
        · have hle1 : x + 1 ≤ j := by omega
          rw [ite_true' hle1, ite_true' hle]
        · have hnot1 : ¬ (x + 1 ≤ j) := by omega
          rw [ite_false' hnot1, ite_false' hle, Vec32.get_set_ne _ (by omega) (by omega) hxj]
  refine ⟨rfl, hV, fun u w huw => ?_, fun u => ?_⟩
  · have hget : (Dom4.allDom V).getAllow (f (emb u) (emb w)).val u.val =
        (Dom4.allDom.buildVec ((1 <<< V) - 1) 0 V (Vec32.replicate 0)).get u.val := by
      generalize f (emb u) (emb w) = q
      fin_cases q <;> rfl
    rw [hget, hbuild 0 V _ (by omega) u.val (by have := u.isLt; omega),
        ite_true' (Nat.zero_le _), testBit_clearMask32 _ _ (by have := w.isLt; omega),
        testBit_vMask, decide_eq_true w.isLt, Bool.true_and,
        Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
        decide_eq_false (Fin.val_ne_of_ne huw)]
    rfl
  · change ExcInv f (emb u) ((Vec32.replicate 5).get u.val)
    rw [Vec32.get_replicate]
    trivial

private theorem tmplCol_lt4 (isU : Bool) (x y : ℕ) : tmplCol isU x y < 4 := by
  unfold tmplCol
  by_cases h : (x == y) = true
  · rw [ite_bool_true' h]; decide
  · rw [ite_bool_false' (Bool.eq_false_iff.mpr h)]
    exact Nat.mod_lt _ (by decide)

private def pinTemplateInner (isU : Bool) (mp : Vec16 ℕ) (x ux x2 remY : ℕ) (dy : Dom4) : Dom4 :=
  match remY with
  | 0 => dy
  | rY + 1 =>
    pinTemplateInner isU mp x ux (x2 + 1) rY (dy.pinEdge ux (mp.get x2) (tmplCol isU x x2))

private def pinTemplateOuter (isU : Bool) (root : ℕ) (mp : Vec16 ℕ) (x remX : ℕ) (d : Dom4) : Dom4 :=
  match remX with
  | 0 => d
  | rX + 1 =>
    let ux := mp.get x
    let d1 := d.pinEdge root ux 3
    pinTemplateOuter isU root mp (x + 1) rX
      (pinTemplateInner isU mp x ux (x + 1) (16 - (x + 1)) d1)

private theorem pinTemplateEdges_eq_outer (isU : Bool) (root : ℕ) (mp : Vec16 ℕ) (d0 : Dom4) :
    pinTemplateEdges isU root mp d0 = pinTemplateOuter isU root mp 0 16 d0 := by
  have hY : ∀ (x ux x2 remY : ℕ) (dy : Dom4),
      pinTemplateEdges.loopX.loopY isU mp x ux x2 remY dy =
        pinTemplateInner isU mp x ux x2 remY dy := by
    intro x ux x2 remY
    induction remY generalizing x2 with
    | zero => intro dy; rfl
    | succ rY ih => intro dy; simp only [pinTemplateEdges.loopX.loopY, pinTemplateInner, ih]
  have hX : ∀ (x remX : ℕ) (d : Dom4),
      pinTemplateEdges.loopX (isU := isU) (root := root) (mp := mp) x remX d =
        pinTemplateOuter isU root mp x remX d := by
    intro x remX
    induction remX generalizing x with
    | zero => intro d; rfl
    | succ rX ih => intro d; simp only [pinTemplateEdges.loopX, pinTemplateOuter, hY, ih]
  exact hX 0 16 d0

private theorem pinTemplateEdges_preserves {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} {d0 : Dom4} (hsat : SatisfiesDom4 f V emb d0)
    (isU : Bool) {root : ℕ} (hroot : root < V) (mp : Vec16 ℕ)
    {i : ℕ} (hi_eq : (i == 1) = isU) {ψ : Fin 16 → Fin 62}
    (hP : IsClebschParam f (emb ⟨root, hroot⟩) i ψ)
    (hmp_lt : ∀ x < 16, mp.get x < V)
    (hmp_emb : ∀ x : Fin 16, emb ⟨mp.get x.val, hmp_lt x.val x.isLt⟩ = ψ x) :
    SatisfiesDom4 f V emb (pinTemplateEdges isU root mp d0) := by
  rw [pinTemplateEdges_eq_outer]
  have hinner : ∀ (x : ℕ) (hx : x < 16) (x2 remY : ℕ) (dy : Dom4),
      x < x2 → x2 + remY = 16 → SatisfiesDom4 f V emb dy →
      SatisfiesDom4 f V emb (pinTemplateInner isU mp x (mp.get x) x2 remY dy) := by
    intro x hx x2 remY
    induction remY generalizing x2 with
    | zero => intro dy _ _ hdy; exact hdy
    | succ rY ihY =>
      intro dy hlt hsum hdy
      have hx2 : x2 < 16 := by omega
      unfold pinTemplateInner
      refine ihY (x2 + 1) _ (by omega) (by omega) ?_
      refine pinEdge_preserves hf hdy (hmp_lt x hx) (hmp_lt x2 hx2) (tmplCol_lt4 isU x x2)
        fun _ => ?_
      rw [hmp_emb ⟨x, hx⟩, hmp_emb ⟨x2, hx2⟩,
          hP.2.2.2 ⟨x, hx⟩ ⟨x2, hx2⟩ (fun e => by have := congrArg Fin.val e; dsimp at this; omega),
          hi_eq]
  have houter : ∀ (x remX : ℕ) (d : Dom4), x + remX = 16 → SatisfiesDom4 f V emb d →
      SatisfiesDom4 f V emb (pinTemplateOuter isU root mp x remX d) := by
    intro x remX
    induction remX generalizing x with
    | zero => intro d _ hd; exact hd
    | succ rX ihX =>
      intro d hsum hd
      have hx : x < 16 := by omega
      unfold pinTemplateOuter
      apply ihX (x + 1) _ (by omega)
      apply hinner x hx (x + 1) (16 - (x + 1)) _ (by omega) (by omega)
      refine pinEdge_preserves hf hd hroot (hmp_lt x hx) (by decide) fun _ => ?_
      rw [hmp_emb ⟨x, hx⟩]
      have hmem := hP.mem_nbhd ⟨x, hx⟩
      rw [(mem_filter.mp hmem).2.2]
      rfl
  exact houter 0 16 d0 rfl hsat

private theorem clearNonNbrRange_preserves {f : Fin 62 → Fin 62 → Fin 4} (hf : SymTriangleFree4 f)
    {V : ℕ} {emb : Fin V → Fin 62} {root : ℕ} (hroot : root < V) :
    ∀ (start rem : ℕ) (d : Dom4),
      start + rem ≤ V →
      (∀ (w : ℕ) (hw : w < V), start ≤ w → w < start + rem →
        w ≠ root → (f (emb ⟨root, hroot⟩) (emb ⟨w, hw⟩)).val ≠ 3) →
      SatisfiesDom4 f V emb d →
      SatisfiesDom4 f V emb (clearNonNbrRange root start rem d) := by
  intro start rem
  induction rem generalizing start with
  | zero => intro d _ _ hd; exact hd
  | succ r ih =>
    intro d hle hnon hd
    have hs : start < V := by omega
    unfold clearNonNbrRange
    refine ih (start + 1) _ (by omega)
      (fun w hw h1 h2 hne => hnon w hw (by omega) (by omega) hne) ?_
    exact clearEdge_preserves hf hd (by decide) hroot hs
      (fun hne => hnon start hs le_rfl (by omega) hne.symm)

/-- Every `(f2, u, v)` pair produced by `exists_overlap_pair_62` canonically embeds into some
`m ∈ enumMode1Models` satisfying `initModelDom m`. -/
private theorem exists_mode1_embedding {f2 : Fin 62 → Fin 62 → Fin 4}
    (hf2 : SymTriangleFree4 f2) {u v : Fin 62} (huv : u ≠ v) (hf2_uv : f2 u v = 2)
    (hdu : degCol4 f2 3 u = 16) (hdv : degCol4 f2 3 v = 16)
    (hk4 : 4 ≤ (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card)
    (hk14 : (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card ≤ 14) :
    ∃ (m : ModelSpec) (emb : Fin (34 - m.k) → Fin 62),
      m ∈ enumMode1Models ∧
      Function.Injective emb ∧
      SatisfiesDom4 f2 (34 - m.k) emb (initModelDom m) := by
  obtain ⟨iu0, ψu0, hPu0⟩ := exists_clebschParam hf2 u hdu
  obtain ⟨iv0, ψv0, hPv0⟩ := exists_clebschParam hf2 v hdv
  -- 1. Swap `(u, v)` if `(iu0, iv0) = (1, 0)` so `(iu, iv) ∈ [(0, 0), (0, 1), (1, 1)]`.
  have hord : ∃ (u' v' : Fin 62) (iu iv : ℕ) (ψu1 ψv1 : Fin 16 → Fin 62),
      u' ≠ v' ∧ f2 u' v' = 2 ∧
      (iu, iv) ∈ ([(0, 0), (0, 1), (1, 1)] : List (ℕ × ℕ)) ∧
      4 ≤ (nbhd4 f2 3 u' ∩ nbhd4 f2 3 v').card ∧
      (nbhd4 f2 3 u' ∩ nbhd4 f2 3 v').card ≤ 14 ∧
      IsClebschParam f2 u' iu ψu1 ∧ IsClebschParam f2 v' iv ψv1 := by
    rcases hPu0.1 with rfl | rfl <;> rcases hPv0.1 with rfl | rfl
    · exact ⟨u, v, 0, 0, ψu0, ψv0, huv, hf2_uv, by simp, hk4, hk14, hPu0, hPv0⟩
    · exact ⟨u, v, 0, 1, ψu0, ψv0, huv, hf2_uv, by simp, hk4, hk14, hPu0, hPv0⟩
    · refine ⟨v, u, 0, 1, ψv0, ψu0, huv.symm, (hf2.1 u v).symm.trans hf2_uv, by simp, ?_, ?_, hPv0, hPu0⟩
      · rwa [inter_comm]
      · rwa [inter_comm]
    · exact ⟨u, v, 1, 1, ψu0, ψv0, huv, hf2_uv, by simp, hk4, hk14, hPu0, hPv0⟩
  clear hPu0 hPv0 hdu hdv hk4 hk14 hf2_uv huv iu0 iv0 ψu0 ψv0 u v
  obtain ⟨u, v, iu, iv, ψu1, ψv0, huv, hf2_uv, hiuv_mem, hk4, hk14, hPu1, hPv0⟩ := hord
  let k := (nbhd4 f2 3 u ∩ nbhd4 f2 3 v).card
  -- 2. Canonicalize `u`'s overlap bitmask under `Aut(Tu)`.
  let mask1 := maskOfPred (fun x => decide (ψu1 x ∈ nbhd4 f2 3 v))
  have hpop_mask : ∀ {ψ : Fin 16 → Fin 62}, IsClebschParam f2 u iu ψ →
      pop32 (maskOfPred (fun x => decide (ψ x ∈ nbhd4 f2 3 v))) = k := by
    intro ψ hP
    rw [pop32_eq_card_of_high_clear (V := 16) (by decide) _
        (fun j hj _ => maskOfPred_high_clear _ j hj)]
    dsimp [k]
    refine card_bij (fun j hj => ψ ⟨j, mem_range.mp (mem_filter.mp hj).1⟩) ?_ ?_ ?_
    · intro j hj
      obtain ⟨hjr, hbit⟩ := mem_filter.mp hj
      have hj16 := mem_range.mp hjr
      rw [maskOfPred_testBit (fun x => decide (ψ x ∈ nbhd4 f2 3 v)) ⟨j, hj16⟩,
          decide_eq_true_eq] at hbit
      exact mem_inter.mpr ⟨hP.mem_nbhd ⟨j, hj16⟩, hbit⟩
    · intro j1 hj1 j2 hj2 heq
      exact congrArg Fin.val (hP.2.1 heq)
    · intro z hz
      obtain ⟨hzu, hzv⟩ := mem_inter.mp hz
      rw [← hP.2.2.1] at hzu
      obtain ⟨x, _, rfl⟩ := mem_image.mp hzu
      refine ⟨x.val, mem_filter.mpr ⟨mem_range.mpr x.isLt, ?_⟩, rfl⟩
      rw [maskOfPred_testBit, decide_eq_true_eq]; exact hzv
  have hpop1 : pop32 mask1 = k := hpop_mask hPu1
  have hmask1_lt : mask1 < 2 ^ 16 := lt_65536_of_high_clear (maskOfPred_high_clear _)
  let isUu : Bool := iu == 1
  let bmpU : Tree11 := if isUu then u16CanonBmp else t16CanonBmp
  have horb : ∃ (p : ℕ), isValidPackedAut isUu p = true ∧
      isCanonMask bmpU (applyPackedPermMask p mask1) = true := by
    have hm0 : (0 <<< 5) ||| mask1 = mask1 := by simp
    cases hisUu : isUu
    · have hwalk := checkOrbitsWalk_sound false t16CanonBmp 32 11 0 t16WitnessTree
        t16_orbits_complete mask1 hmask1_lt
        (by show 4 ≤ pop32 ((0 <<< 5) ||| mask1); rw [hm0, hpop1]; exact hk4)
        (by show pop32 ((0 <<< 5) ||| mask1) ≤ 14; rw [hm0, hpop1]; exact hk14)
      obtain ⟨aidx, haidx, hcan⟩ := hwalk
      have hval : isValidPackedAut false (getPackedAut false aidx) = true := by
        have hv := t16Auts_valid
        rw [List.all_eq_true] at hv
        exact hv aidx (List.mem_range.mpr haidx)
      dsimp [bmpU]; rw [hisUu]; exact ⟨getPackedAut false aidx, hval, by simpa using hcan⟩
    · have hwalk := checkOrbitsWalk_sound true u16CanonBmp 160 11 0 u16WitnessTree
        u16_orbits_complete mask1 hmask1_lt
        (by show 4 ≤ pop32 ((0 <<< 5) ||| mask1); rw [hm0, hpop1]; exact hk4)
        (by show pop32 ((0 <<< 5) ||| mask1) ≤ 14; rw [hm0, hpop1]; exact hk14)
      obtain ⟨aidx, haidx, hcan⟩ := hwalk
      have hval : isValidPackedAut true (getPackedAut true aidx) = true := by
        have hv := u16Auts_valid
        rw [List.all_eq_true] at hv
        exact hv aidx (List.mem_range.mpr haidx)
      dsimp [bmpU]; rw [hisUu]; exact ⟨getPackedAut true aidx, hval, by simpa using hcan⟩
  obtain ⟨pu, hpu_val, hpu_can⟩ := horb
  let αu := permOfPacked isUu pu hpu_val
  let ψu : Fin 16 → Fin 62 := fun x => ψu1 (αu.symm x)
  have hPu : IsClebschParam f2 u iu ψu := hPu1.comp_aut αu (permOfPacked_tmplCol isUu pu hpu_val)
  let maskU := maskOfPred (fun x => decide (ψu x ∈ nbhd4 f2 3 v))
  have hmaskU_eq : applyPackedPermMask pu mask1 = maskU :=
    applyPackedPermMask_maskOfPred isUu pu hpu_val _
  rw [hmaskU_eq] at hpu_can
  have hpopU : pop32 maskU = k := hpop_mask hPu
  have hmaskU_lt : maskU < 2 ^ 16 := lt_65536_of_high_clear (maskOfPred_high_clear _)
  let au := listOfMask16 maskU
  have hau_in_byPop : au ∈ (collectCanonMasksByPop bmpU).get k := by
    rw [← hpopU]
    exact mem_collectCanonMasksByPop bmpU (canonBmp_shaped isUu) maskU hmaskU_lt
      (by rw [hpopU]; exact hk4) (by rw [hpopU]; exact hk14) hpu_can
  have hau_len : au.length = k := by
    dsimp [au, listOfMask16]
    rw [← card_filter_range_eq_length,
        ← pop32_eq_card_of_high_clear (V := 16) (by decide) maskU
          (fun j hj _ => maskOfPred_high_clear _ j hj),
        hpopU]
  have hau_ne : au ≠ [] := by intro hnil; rw [hnil] at hau_len; dsimp at hau_len; omega
  have hau_nd : au.Nodup := List.Nodup.filter _ List.nodup_range
  have hau_mem_iff : ∀ a : ℕ, a ∈ au ↔ ∃ ha : a < 16, ψu ⟨a, ha⟩ ∈ nbhd4 f2 3 v := by
    intro a
    simp only [au, listOfMask16, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨ha, hbit⟩
      rw [maskOfPred_testBit _ ⟨a, ha⟩, decide_eq_true_eq] at hbit
      exact ⟨ha, hbit⟩
    · rintro ⟨ha, hmem⟩
      refine ⟨ha, ?_⟩
      rw [maskOfPred_testBit _ ⟨a, ha⟩, decide_eq_true_eq]; exact hmem
  -- 3. Pin `v`'s first overlap template index to `0`, then lex-minimize over `Stab(0)`.
  let u0 := au.head hau_ne
  have hu0_mem : u0 ∈ au := List.head_mem hau_ne
  obtain ⟨hu0_lt, hu0_inV⟩ := (hau_mem_iff u0).mp hu0_mem
  let y0 : Fin 16 := invParam ψv0 (ψu ⟨u0, hu0_lt⟩)
  have hy0_eq : ψv0 y0 = ψu ⟨u0, hu0_lt⟩ := apply_invParam hPv0 hu0_inV
  have htransV : ∃ β1 : Equiv.Perm (Fin 16), β1 y0 = 0 ∧
      ∀ x y : Fin 16, x ≠ y →
        tmplCol (iv == 1) (β1 x).val (β1 y).val = tmplCol (iv == 1) x.val y.val := by
    rcases hPv0.1 with hiv | hiv
    · obtain ⟨σ, hσ0, hσc⟩ := clebschT16_vertexTransitive y0
      refine ⟨σ, hσ0, fun x y hxy => ?_⟩
      have hb : (iv == 1) = false := by subst hiv; rfl
      rw [hb, tmplCol_spec false (σ x) (σ y) (σ.injective.ne hxy), tmplCol_spec false x y hxy]
      exact congrArg Fin.val (hσc x y hxy)
    · obtain ⟨σ, hσ0, hσc⟩ := clebschU16_vertexTransitive y0
      refine ⟨σ, hσ0, fun x y hxy => ?_⟩
      have hb : (iv == 1) = true := by subst hiv; rfl
      rw [hb, tmplCol_spec true (σ x) (σ y) (σ.injective.ne hxy), tmplCol_spec true x y hxy]
      exact congrArg Fin.val (hσc x y hxy)
  obtain ⟨β1, hβ1_0, hβ1_col⟩ := htransV
  let ψv1 : Fin 16 → Fin 62 := fun y => ψv0 (β1.symm y)
  have hPv1 : IsClebschParam f2 v iv ψv1 := hPv0.comp_aut β1 hβ1_col
  have hψv1_0 : ψv1 0 = ψu ⟨u0, hu0_lt⟩ := by
    dsimp [ψv1]
    have : β1.symm 0 = y0 := Equiv.symm_apply_eq β1 |>.mpr hβ1_0.symm
    rw [this, hy0_eq]
  let vOfU1 : ℕ → ℕ := fun a =>
    if ha : a < 16 then (invParam ψv1 (ψu ⟨a, ha⟩)).val else 0
  let av1 : List ℕ := au.map vOfU1
  have hvOfU1_lt : ∀ a ∈ au, vOfU1 a < 16 := by
    intro a ha
    obtain ⟨ha16, _⟩ := (hau_mem_iff a).mp ha
    dsimp [vOfU1]; rw [dite_true' ha16]; exact (invParam ψv1 _).isLt
  have hvOfU1_spec : ∀ (a : ℕ) (ha : a ∈ au),
      ψv1 ⟨vOfU1 a, hvOfU1_lt a ha⟩ = ψu ⟨a, ((hau_mem_iff a).mp ha).1⟩ := by
    intro a ha
    obtain ⟨ha16, haV⟩ := (hau_mem_iff a).mp ha
    have heq_fin : (⟨vOfU1 a, hvOfU1_lt a ha⟩ : Fin 16) = invParam ψv1 (ψu ⟨a, ha16⟩) := by
      ext; dsimp [vOfU1]; rw [dite_true' ha16]
    rw [heq_fin]; exact apply_invParam hPv1 haV
  have hvOfU1_u0 : vOfU1 u0 = 0 := by
    dsimp [vOfU1]; rw [dite_true' hu0_lt, ← hψv1_0, invParam_apply hPv1.2.1 0]; rfl
  let isUv : Bool := iv == 1
  let st : List ℕ := if isUv then u16Stab0 else t16Stab0
  obtain ⟨hid_mem, hst_val, hst_closed⟩ := stab0_valid_and_closed isUv
  have hst_ne : st ≠ [] := List.ne_nil_of_mem hid_mem
  obtain ⟨q0, hq0_mem, hq0_min⟩ := exists_lexMin_map (fun q => av1.map (permAt q)) hst_ne
  have hq0_props : permAt q0 0 = 0 ∧ isValidPackedAut isUv q0 = true := by
    have hall := List.all_eq_true.mp hst_val q0 hq0_mem
    simpa [Bool.and_eq_true, beq_iff_eq] using hall
  let β2 := permOfPacked isUv q0 hq0_props.2
  let ψv : Fin 16 → Fin 62 := fun y => ψv1 (β2.symm y)
  have hPv : IsClebschParam f2 v iv ψv := hPv1.comp_aut β2 (permOfPacked_tmplCol isUv q0 hq0_props.2)
  let av : List ℕ := av1.map (permAt q0)
  have hav_eq_map : av = au.map (fun a => permAt q0 (vOfU1 a)) := by simp [av, av1, List.map_map]
  have hav_len : au.length = av.length := by rw [hav_eq_map, List.length_map]
  have hav_lt : ∀ b ∈ av, b < 16 := by
    intro b hb
    rw [hav_eq_map, List.mem_map] at hb
    obtain ⟨a, _, rfl⟩ := hb
    exact permAt_lt16 q0 _
  have hav_head : av.head? = some 0 := by
    cases hcons : au with
    | nil => exact (hau_ne hcons).elim
    | cons a0 arest =>
      have ha0_eq : u0 = a0 := by dsimp [u0]; simp [hcons]
      rw [hav_eq_map, hcons, List.map_cons, List.head?_cons, ← ha0_eq, hvOfU1_u0, hq0_props.1]
  have hmap_inj : Set.InjOn (fun a => permAt q0 (vOfU1 a)) {a | a ∈ au} := by
    intro a1 ha1 a2 ha2 heq
    have h1 := hvOfU1_lt a1 ha1
    have h2 := hvOfU1_lt a2 ha2
    have hβ : β2 ⟨vOfU1 a1, h1⟩ = β2 ⟨vOfU1 a2, h2⟩ := by
      ext; rw [permOfPacked_val, permOfPacked_val]; exact heq
    have hv_eq : (⟨vOfU1 a1, h1⟩ : Fin 16) = ⟨vOfU1 a2, h2⟩ := β2.injective hβ
    have hψ_eq : ψu ⟨a1, ((hau_mem_iff a1).mp ha1).1⟩ = ψu ⟨a2, ((hau_mem_iff a2).mp ha2).1⟩ := by
      rw [← hvOfU1_spec a1 ha1, ← hvOfU1_spec a2 ha2, hv_eq]
    exact congrArg Fin.val (hPu.2.1 hψ_eq)
  have hav_nd : av.Nodup := by
    rw [hav_eq_map]
    exact hau_nd.map_on (fun a1 ha1 a2 ha2 h => hmap_inj ha1 ha2 h)
  have hlex : isLexMinStab0 (iv == 1) av = true := by
    unfold isLexMinStab0
    change (st.all fun p => lexLeList av (av.map (permAt p))) = true
    rw [List.all_eq_true]
    intro p hp
    have hcomp_in : compPackedPerm p q0 ∈ st := by
      have h1 := List.all_eq_true.mp hst_closed p hp
      have h2 := List.all_eq_true.mp h1 q0 hq0_mem
      exact of_decide_eq_true h2
    have hmap_comp : av.map (permAt p) = av1.map (permAt (compPackedPerm p q0)) := by
      simp only [av, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact (stab0_comp_permAt isUv p hp q0 hq0_mem _
        (List.mem_range.mpr (hvOfU1_lt a ha))).symm
    rw [hmap_comp]
    exact hq0_min _ hcomp_in
  have hpair_eq : ∀ p ∈ au.zip av,
      ∃ (ha : p.1 < 16) (hb : p.2 < 16), ψv ⟨p.2, hb⟩ = ψu ⟨p.1, ha⟩ := by
    have hzip_map : ∀ (l : List ℕ), (∀ a ∈ l, a ∈ au) →
        ∀ p ∈ l.zip (l.map (fun a => permAt q0 (vOfU1 a))),
          p.1 ∈ au ∧ p.2 = permAt q0 (vOfU1 p.1) := by
      intro l
      induction l with
      | nil => intro _ p hp; simp at hp
      | cons a as ih =>
        intro hsub p hp
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hrest
        · exact ⟨hsub a (List.mem_cons_self ..), rfl⟩
        · exact ih (fun x hx => hsub x (List.mem_cons_of_mem a hx)) p hrest
    intro p hp
    rw [hav_eq_map] at hp
    obtain ⟨ha_in, hp2⟩ := hzip_map au (fun _ h => h) p hp
    have ha16 := ((hau_mem_iff p.1).mp ha_in).1
    have hb16 : p.2 < 16 := by rw [hp2]; exact permAt_lt16 q0 _
    refine ⟨ha16, hb16, ?_⟩
    have hβ_eq : β2 ⟨vOfU1 p.1, hvOfU1_lt p.1 ha_in⟩ = ⟨p.2, hb16⟩ := by
      ext; rw [permOfPacked_val]; exact hp2.symm
    dsimp [ψv]
    rw [← hβ_eq, Equiv.symm_apply_apply, hvOfU1_spec p.1 ha_in]
  have hcol_zip : ∀ p1 ∈ au.zip av, ∀ p2 ∈ au.zip av, p1.1 ≠ p2.1 →
      tmplCol (iu == 1) p1.1 p2.1 = tmplCol (iv == 1) p1.2 p2.2 := by
    intro p1 hp1 p2 hp2 hne1
    obtain ⟨ha1, hb1, he1⟩ := hpair_eq p1 hp1
    obtain ⟨ha2, hb2, he2⟩ := hpair_eq p2 hp2
    have hne_u : (⟨p1.1, ha1⟩ : Fin 16) ≠ ⟨p2.1, ha2⟩ := fun e => hne1 (congrArg Fin.val e)
    have hne_v : (⟨p1.2, hb1⟩ : Fin 16) ≠ ⟨p2.2, hb2⟩ := by
      intro e
      have : ψu ⟨p1.1, ha1⟩ = ψu ⟨p2.1, ha2⟩ := by rw [← he1, ← he2, e]
      exact hne_u (hPu.2.1 this)
    rw [← hPu.2.2.2 ⟨p1.1, ha1⟩ ⟨p2.1, ha2⟩ hne_u,
        ← hPv.2.2.2 ⟨p1.2, hb1⟩ ⟨p2.2, hb2⟩ hne_v, he1, he2]
  have hav_mem : av ∈ enumAvForAu iu iv au :=
    mem_enumAvForAu hav_len hau_ne hau_nd hav_nd hav_lt hav_head hlex hcol_zip
  -- 4. Prove `m := ⟨k, iu, iv, au, av⟩ ∈ enumMode1Models`.
  let m : ModelSpec := ⟨k, iu, iv, au, av⟩
  have hm_mem : m ∈ enumMode1Models := by
    unfold enumMode1Models
    rw [List.mem_flatMap]
    refine ⟨(iu, iv), hiuv_mem, ?_⟩
    dsimp only
    rw [List.mem_flatMap]
    refine ⟨k - 4, List.mem_range.mpr (by omega), ?_⟩
    have hk_add : 4 + (k - 4) = k := by omega
    rw [hk_add, List.mem_flatMap]
    have hbyPop : ((if iu == 1 then collectCanonMasksByPop u16CanonBmp
        else collectCanonMasksByPop t16CanonBmp).get k) =
        (collectCanonMasksByPop bmpU).get k := by
      dsimp [bmpU, isUu]
      by_cases h : (iu == 1) = true
      · rw [ite_bool_true' h, ite_bool_true' h]
      · have h' : (iu == 1) = false := Bool.eq_false_iff.mpr h
        rw [ite_bool_false' h', ite_bool_false' h']
    rw [hbyPop]
    exact ⟨au, hau_in_byPop, List.mem_map.mpr ⟨av, hav_mem, rfl⟩⟩
  -- 5. Construct `emb : Fin (34 - k) → Fin 62` via `checkModelWF_of_mem hm_mem`.
  have hwf := checkModelWF_of_mem hm_mem
  unfold checkModelWF at hwf
  let V := 34 - m.k
  let mu0_iau := fillOverlapMap m.au 0 (Vec16.replicate 0) 0
  let mu0 := mu0_iau.1
  let iau := mu0_iau.2
  let mv0_iav := fillOverlapMap m.av 0 (Vec16.replicate 0) 0
  let mv0 := mv0_iav.1
  let iav := mv0_iav.2
  let mu := fillPrivateMap 0 16 (2 + m.k) iau mu0
  let mv := fillPrivateMap 0 16 18 iav mv0
  let invU := buildInvVec mu
  let invV := buildInvVec mv
  change ((4 <= m.k && m.k <= 14) && (m.au.length == m.k && m.av.length == m.k) &&
    ((List.range 16).all fun x =>
      let w := mu.get x
      2 <= w && w < 18 && invU.get w == x &&
      decide (w < 2 + m.k) == iau.testBit x && decide (x ∈ m.au) == iau.testBit x) &&
    ((List.range 16).all fun y =>
      let w := mv.get y
      ((2 <= w && w < 2 + m.k) || (18 <= w && w < V)) && invV.get w == y &&
      decide (w < 2 + m.k) == iav.testBit y && decide (y ∈ m.av) == iav.testBit y) &&
    ((List.range m.k).all fun idx =>
      let w := 2 + idx
      invU.get w < 16 && invV.get w < 16 &&
      mu.get (invU.get w) == w && mv.get (invV.get w) == w &&
      m.au.getD idx 99 == invU.get w && m.av.getD idx 99 == invV.get w) &&
    ((List.range (16 - m.k)).all fun d =>
      let w := 2 + m.k + d
      invU.get w < 16 && mu.get (invU.get w) == w && !iau.testBit (invU.get w)) &&
    ((List.range (16 - m.k)).all fun d =>
      let w := 18 + d
      invV.get w < 16 && mv.get (invV.get w) == w && !iav.testBit (invV.get w))) = true at hwf
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨hk4', hk14'⟩, _⟩, hwf_u⟩, hwf_v⟩, hwf_ov⟩, hwf_pu⟩, hwf_pv⟩
  have hmk : m.k = k := rfl
  have hk4k : 4 ≤ k := hk4
  have hk14k : k ≤ 14 := hk14
  have hVk : V = 34 - k := rfl
  have hinvU_lt : ∀ w : ℕ, 2 ≤ w → w < 18 → invU.get w < 16 := by
    intro w hw2 hw18
    by_cases hlt : w < 2 + m.k
    · have h := hwf_ov (w - 2) (by omega)
      have hw_eq : 2 + (w - 2) = w := by omega
      rw [hw_eq] at h; exact of_decide_eq_true h.1.1.1.1.1
    · have h := hwf_pu (w - (2 + m.k)) (by omega)
      have hw_eq : 2 + m.k + (w - (2 + m.k)) = w := by omega
      rw [hw_eq] at h; exact of_decide_eq_true h.1.1
  have hinvV_lt : ∀ w : ℕ, 18 ≤ w → w < V → invV.get w < 16 := by
    intro w hw18 hwV
    have h := hwf_pv (w - 18) (by dsimp [V] at hwV; omega)
    have hw_eq : 18 + (w - 18) = w := by omega
    rw [hw_eq] at h; exact of_decide_eq_true h.1.1
  let emb : Fin V → Fin 62 := fun w =>
    if hw0 : w.val = 0 then u
    else if hw1 : w.val = 1 then v
    else if hw18 : w.val < 18 then ψu ⟨invU.get w.val, hinvU_lt w.val (by omega) hw18⟩
    else ψv ⟨invV.get w.val, hinvV_lt w.val (by omega) w.isLt⟩
  have hemb_0 : emb ⟨0, by omega⟩ = u := by dsimp [emb]
  have hemb_1 : emb ⟨1, by omega⟩ = v := by dsimp [emb]
  have hmu_lt : ∀ x < 16, mu.get x < V := by
    intro x hx
    have h := hwf_u x hx
    have h18 : mu.get x < 18 := of_decide_eq_true h.1.1.1.2
    dsimp [V]; omega
  have hmv_lt : ∀ y < 16, mv.get y < V := by
    intro y hy
    have h := hwf_v y hy
    rcases Bool.or_eq_true_iff.mp h.1.1.1 with h1 | h2
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      dsimp [V]; omega
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
      exact h2.2
  have hemb_mu : ∀ x : Fin 16, emb ⟨mu.get x.val, hmu_lt x.val x.isLt⟩ = ψu x := by
    intro x
    have h := hwf_u x.val x.isLt
    have hw2 : 2 ≤ mu.get x.val := of_decide_eq_true h.1.1.1.1
    have hw18 : mu.get x.val < 18 := of_decide_eq_true h.1.1.1.2
    have hinv : invU.get (mu.get x.val) = x.val := beq_iff_eq.mp h.1.1.2
    dsimp [emb]
    rw [dite_false' (show ¬ mu.get x.val = 0 by omega),
      dite_false' (show ¬ mu.get x.val = 1 by omega), dite_true' hw18]
    congr 1; ext; exact hinv
  have hgetD_zip : ∀ idx < k,
      (au.getD idx 99, av.getD idx 99) ∈ au.zip av := by
    have haux : ∀ (l1 l2 : List ℕ) (idx : ℕ), l1.length = l2.length → idx < l1.length →
        (l1.getD idx 99, l2.getD idx 99) ∈ l1.zip l2 := by
      intro l1
      induction l1 with
      | nil => intro _ _ _ hlt; simp at hlt
      | cons a1 as1 ih =>
        intro l2 idx hlen' hlt
        cases l2 with
        | nil => simp at hlen'
        | cons a2 as2 =>
          cases idx with
          | zero => simp [List.getD]
          | succ j =>
            simp only [List.getD_cons_succ, List.zip_cons_cons, List.mem_cons]
            exact Or.inr (ih as2 j (by simp at hlen'; exact hlen') (by simp at hlt; exact hlt))
    intro idx hidx
    exact haux au av idx hav_len (by rw [hau_len]; exact hidx)
  have hemb_mv : ∀ y : Fin 16, emb ⟨mv.get y.val, hmv_lt y.val y.isLt⟩ = ψv y := by
    intro y
    have h := hwf_v y.val y.isLt
    have hinv : invV.get (mv.get y.val) = y.val := beq_iff_eq.mp h.1.1.2
    rcases Bool.or_eq_true_iff.mp h.1.1.1 with h1 | h2
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      let idx := mv.get y.val - 2
      have hidx : idx < m.k := by omega
      have hw_eq : 2 + idx = mv.get y.val := by omega
      have hov := hwf_ov idx hidx
      rw [hw_eq] at hov
      have hau_d : au.getD idx 99 = invU.get (mv.get y.val) := beq_iff_eq.mp hov.1.2
      have hav_d : av.getD idx 99 = invV.get (mv.get y.val) := beq_iff_eq.mp hov.2
      obtain ⟨ha16, hb16, hpair⟩ := hpair_eq _ (hgetD_zip idx hidx)
      have hw18 : mv.get y.val < 18 := by omega
      dsimp [emb]
      rw [dite_false' (show ¬ mv.get y.val = 0 by omega),
        dite_false' (show ¬ mv.get y.val = 1 by omega), dite_true' hw18]
      have hfin_u : (⟨invU.get (mv.get y.val), hinvU_lt _ h1.1 hw18⟩ : Fin 16) =
          ⟨au.getD idx 99, ha16⟩ := Fin.ext hau_d.symm
      have hfin_v : y = ⟨av.getD idx 99, hb16⟩ := Fin.ext (hinv.symm.trans hav_d.symm)
      rw [hfin_u, hfin_v, hpair]
    · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
      have hnot18 : ¬ (mv.get y.val < 18) := by omega
      dsimp [emb]
      rw [dite_false' (show ¬ mv.get y.val = 0 by omega),
        dite_false' (show ¬ mv.get y.val = 1 by omega), dite_false' hnot18]
      congr 1; ext; exact hinv
  -- Private `v`-vertices (`iav.testBit y.val = false`) do not lie in `nbhd4 f2 3 u`.
  have hpriv_v_not_u : ∀ y : Fin 16, iav.testBit y.val = false → ψv y ∉ nbhd4 f2 3 u := by
    intro y hy_false hin_u
    rw [← hPu.2.2.1] at hin_u
    obtain ⟨x, _, hxy⟩ := mem_image.mp hin_u
    have hx_inV : ψu x ∈ nbhd4 f2 3 v := hxy ▸ hPv.mem_nbhd y
    have hx_au : x.val ∈ au := (hau_mem_iff x.val).mpr ⟨x.isLt, hx_inV⟩
    have hy_eq_map : y.val = permAt q0 (vOfU1 x.val) := by
      have hβ_eq : β2 ⟨vOfU1 x.val, hvOfU1_lt x.val hx_au⟩ = y := by
        have hψ1 : ψv1 (β2.symm y) = ψv1 ⟨vOfU1 x.val, hvOfU1_lt x.val hx_au⟩ :=
          hxy.symm.trans (hvOfU1_spec x.val hx_au).symm
        exact ((Equiv.symm_apply_eq β2).mp (hPv1.2.1 hψ1)).symm
      have hv : (β2 ⟨vOfU1 x.val, hvOfU1_lt x.val hx_au⟩).val = permAt q0 (vOfU1 x.val) :=
        permOfPacked_val isUv q0 hq0_props.2 _
      rw [hβ_eq] at hv
      exact hv
    have hy_av : y.val ∈ av := by
      rw [hav_eq_map]; exact List.mem_map.mpr ⟨x.val, hx_au, hy_eq_map.symm⟩
    have hwf_vy := hwf_v y.val y.isLt
    have hbeq : decide (y.val ∈ m.av) = iav.testBit y.val := beq_iff_eq.mp hwf_vy.2
    rw [decide_eq_true hy_av, hy_false] at hbeq
    simp at hbeq
  -- Private `u`-vertices (`iau.testBit x.val = false`) do not lie in `nbhd4 f2 3 v`.
  have hpriv_u_not_v : ∀ x : Fin 16, iau.testBit x.val = false → ψu x ∉ nbhd4 f2 3 v := by
    intro x hx_false hin_v
    have hx_au : x.val ∈ au := (hau_mem_iff x.val).mpr ⟨x.isLt, hin_v⟩
    have hwf_ux := hwf_u x.val x.isLt
    have hbeq : decide (x.val ∈ m.au) = iau.testBit x.val := beq_iff_eq.mp hwf_ux.2
    rw [decide_eq_true hx_au, hx_false] at hbeq
    simp at hbeq
  -- 6. Injectivity of `emb`.
  have hu_ne_ψu : ∀ x : Fin 16, u ≠ ψu x := fun x h => (mem_filter.mp (hPu.mem_nbhd x)).2.1 h.symm
  have hv_ne_ψv : ∀ y : Fin 16, v ≠ ψv y := fun y h => (mem_filter.mp (hPv.mem_nbhd y)).2.1 h.symm
  have hu_ne_ψv : ∀ y : Fin 16, u ≠ ψv y := by
    intro y h
    have h3 : f2 v (ψv y) = 3 := (mem_filter.mp (hPv.mem_nbhd y)).2.2
    rw [← h, hf2.1 v u, hf2_uv] at h3; revert h3; decide
  have hv_ne_ψu : ∀ x : Fin 16, v ≠ ψu x := by
    intro x h
    have h3 : f2 u (ψu x) = 3 := (mem_filter.mp (hPu.mem_nbhd x)).2.2
    rw [← h, hf2_uv] at h3; revert h3; decide
  have hmu_invU : ∀ w : ℕ, 2 ≤ w → w < 18 → mu.get (invU.get w) = w := by
    intro w hw2 hw18
    by_cases hlt : w < 2 + m.k
    · have h := hwf_ov (w - 2) (by omega)
      have hw_eq : 2 + (w - 2) = w := by omega
      rw [hw_eq] at h; exact beq_iff_eq.mp h.1.1.1.2
    · have h := hwf_pu (w - (2 + m.k)) (by omega)
      have hw_eq : 2 + m.k + (w - (2 + m.k)) = w := by omega
      rw [hw_eq] at h; exact beq_iff_eq.mp h.1.2
  have hmv_invV : ∀ w : ℕ, 18 ≤ w → w < V →
      mv.get (invV.get w) = w ∧ iav.testBit (invV.get w) = false := by
    intro w hw18 hwV
    have h := hwf_pv (w - 18) (by dsimp [V] at hwV; omega)
    have hw_eq : 18 + (w - 18) = w := by omega
    rw [hw_eq] at h
    exact ⟨beq_iff_eq.mp h.1.2, by simpa using h.2⟩
  have hemb_inj : Function.Injective emb := by
    intro w1 w2 heq
    ext
    dsimp [emb] at heq
    by_cases h10 : w1.val = 0
    · rw [dite_true' h10] at heq
      by_cases h20 : w2.val = 0; · omega
      rw [dite_false' h20] at heq
      by_cases h21 : w2.val = 1
      · rw [dite_true' h21] at heq; exact (huv heq).elim
      · rw [dite_false' h21] at heq
        by_cases h218 : w2.val < 18
        · rw [dite_true' h218] at heq; exact (hu_ne_ψu _ heq).elim
        · rw [dite_false' h218] at heq; exact (hu_ne_ψv _ heq).elim
    · rw [dite_false' h10] at heq
      by_cases h11 : w1.val = 1
      · rw [dite_true' h11] at heq
        by_cases h20 : w2.val = 0
        · rw [dite_true' h20] at heq; exact (huv heq.symm).elim
        · rw [dite_false' h20] at heq
          by_cases h21 : w2.val = 1; · omega
          rw [dite_false' h21] at heq
          by_cases h218 : w2.val < 18
          · rw [dite_true' h218] at heq; exact (hv_ne_ψu _ heq).elim
          · rw [dite_false' h218] at heq; exact (hv_ne_ψv _ heq).elim
      · rw [dite_false' h11] at heq
        by_cases h20 : w2.val = 0
        · rw [dite_true' h20] at heq
          by_cases h118 : w1.val < 18
          · rw [dite_true' h118] at heq; exact (hu_ne_ψu _ heq.symm).elim
          · rw [dite_false' h118] at heq; exact (hu_ne_ψv _ heq.symm).elim
        · rw [dite_false' h20] at heq
          by_cases h21 : w2.val = 1
          · rw [dite_true' h21] at heq
            by_cases h118 : w1.val < 18
            · rw [dite_true' h118] at heq; exact (hv_ne_ψu _ heq.symm).elim
            · rw [dite_false' h118] at heq; exact (hv_ne_ψv _ heq.symm).elim
          · rw [dite_false' h21] at heq
            by_cases h118 : w1.val < 18 <;> by_cases h218 : w2.val < 18
            · rw [dite_true' h118, dite_true' h218] at heq
              have hi := congrArg Fin.val (hPu.2.1 heq)
              dsimp at hi
              rw [← hmu_invU w1.val (by omega) h118, ← hmu_invU w2.val (by omega) h218, hi]
            · rw [dite_true' h118, dite_false' h218] at heq
              have hnot := hpriv_v_not_u ⟨invV.get w2.val, hinvV_lt w2.val (by omega) w2.isLt⟩
                (hmv_invV w2.val (by omega) w2.isLt).2
              exact (hnot (heq ▸ hPu.mem_nbhd _)).elim
            · rw [dite_false' h118, dite_true' h218] at heq
              have hnot := hpriv_v_not_u ⟨invV.get w1.val, hinvV_lt w1.val (by omega) w1.isLt⟩
                (hmv_invV w1.val (by omega) w1.isLt).2
              exact (hnot (heq.symm ▸ hPu.mem_nbhd _)).elim
            · rw [dite_false' h118, dite_false' h218] at heq
              have hi := congrArg Fin.val (hPv.2.1 heq)
              dsimp at hi
              rw [← (hmv_invV w1.val (by omega) w1.isLt).1,
                  ← (hmv_invV w2.val (by omega) w2.isLt).1, hi]
  -- 7. Prove `SatisfiesDom4 f2 V emb (initModelDom m)`.
  refine ⟨m, emb, hm_mem, hemb_inj, ?_⟩
  unfold initModelDom
  have hd0 : SatisfiesDom4 f2 V emb ((Dom4.allDom V).pinEdge 0 1 2) := by
    refine pinEdge_preserves hf2 (allDom_satisfies f2 (by omega) emb)
      (by omega) (by omega) (by decide) fun _ => ?_
    rw [hemb_0, hemb_1, hf2_uv]; rfl
  have hd1 : SatisfiesDom4 f2 V emb (pinTemplateEdges (m.iu == 1) 0 mu
      ((Dom4.allDom V).pinEdge 0 1 2)) := by
    refine pinTemplateEdges_preserves hf2 hd0 (m.iu == 1) (by omega) mu rfl
      (by rw [hemb_0]; exact hPu) hmu_lt hemb_mu
  have hd2 : SatisfiesDom4 f2 V emb (pinTemplateEdges (m.iv == 1) 1 mv
      (pinTemplateEdges (m.iu == 1) 0 mu ((Dom4.allDom V).pinEdge 0 1 2))) := by
    refine pinTemplateEdges_preserves hf2 hd1 (m.iv == 1) (by omega) mv rfl
      (by rw [hemb_1]; exact hPv) hmv_lt hemb_mv
  have hd3 : SatisfiesDom4 f2 V emb (clearNonNbrRange 0 18 (V - 18)
      (pinTemplateEdges (m.iv == 1) 1 mv
        (pinTemplateEdges (m.iu == 1) 0 mu ((Dom4.allDom V).pinEdge 0 1 2)))) := by
    refine clearNonNbrRange_preserves hf2 (by omega) 18 (V - 18) _
      (by omega) (fun w hw hw18 _ _ => ?_) hd2
    intro h3
    have hf3 : f2 u (emb ⟨w, hw⟩) = 3 := Fin.ext (by rw [← hemb_0]; exact h3)
    have hnot18 : ¬ (w < 18) := by omega
    have hemb_w : emb ⟨w, hw⟩ = ψv ⟨invV.get w, hinvV_lt w hw18 hw⟩ := by
      dsimp [emb]
      rw [dite_false' (show ¬ w = 0 by omega), dite_false' (show ¬ w = 1 by omega),
        dite_false' hnot18]
    have hne_uw : emb ⟨w, hw⟩ ≠ u := fun e => by
      have := hemb_inj (e.trans hemb_0.symm)
      have := congrArg Fin.val this; dsimp at this; omega
    have hin_u : emb ⟨w, hw⟩ ∈ nbhd4 f2 3 u := mem_filter.mpr ⟨mem_univ _, hne_uw, hf3⟩
    rw [hemb_w] at hin_u
    exact hpriv_v_not_u _ (hmv_invV w hw18 hw).2 hin_u
  refine clearNonNbrRange_preserves hf2 (by omega) (2 + m.k) (16 - m.k) _
    (by omega) (fun w hw hw_lo hw_hi _ => ?_) hd3
  intro h3
  have hf3 : f2 v (emb ⟨w, hw⟩) = 3 := Fin.ext (by rw [← hemb_1]; exact h3)
  have hw18 : w < 18 := by omega
  have hemb_w : emb ⟨w, hw⟩ = ψu ⟨invU.get w, hinvU_lt w (by omega) hw18⟩ := by
    dsimp [emb]
    rw [dite_false' (show ¬ w = 0 by omega), dite_false' (show ¬ w = 1 by omega), dite_true' hw18]
  have hpu := hwf_pu (w - (2 + m.k)) (by omega)
  have hw_eq : 2 + m.k + (w - (2 + m.k)) = w := by omega
  rw [hw_eq] at hpu
  have hiau_f : iau.testBit (invU.get w) = false := by simpa using hpu.2
  have hne_vw : emb ⟨w, hw⟩ ≠ v := fun e => by
    have := hemb_inj (e.trans hemb_1.symm)
    have := congrArg Fin.val this; dsimp at this; omega
  have hin_v : emb ⟨w, hw⟩ ∈ nbhd4 f2 3 v := mem_filter.mpr ⟨mem_univ _, hne_vw, hf3⟩
  rw [hemb_w] at hin_v
  exact hpriv_u_not_v _ hiau_f hin_v

/-! ### Step 4: `R_4(3) ≤ 62` (`TriangleRamsey 4 62`) and unconditional corollaries -/

/-- No symmetric 4-colouring of `Fin 62` is triangle-free. -/
theorem no_symTriangleFree4_62 (f : Fin 62 → Fin 62 → Fin 4) : ¬ SymTriangleFree4 f := by
  intro hf
  obtain ⟨f2, u, v, hf2, huv, hf2_uv, hdu, hdv, hk4, hk14⟩ := exists_overlap_pair_62 hf
  obtain ⟨m, emb, hm, hemb, hsat⟩ := exists_mode1_embedding hf2 huv hf2_uv hdu hdv hk4 hk14
  exact mode1_models_refuted hf2 hm hemb hsat

/-- `R(3, 3, 3, 3) ≤ 62` (`TriangleRamsey 4 62`), the bound of Fettes–Kramer–Radziszowski
(2004), proved in the Lean kernel with standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`) and no external SAT/LRAT certificates. The proof does not use their tables. -/
theorem triangleRamsey_four_62 : TriangleRamsey 4 62 := by
  classical
  intro V K c hK hV hc
  by_contra hno
  obtain ⟨W, hWV, hW62⟩ := exists_subset_card_eq hV
  let eV : Fin 62 ↪o ℕ := W.orderEmbOfFin hW62
  have heV_mem : ∀ i : Fin 62, eV i ∈ V := fun i => hWV (orderEmbOfFin_mem W hW62 i)
  let eK : Fin K.card ↪o ℕ := K.orderEmbOfFin rfl
  let idxK : ℕ → Fin 4 := fun col =>
    if h : ∃ t : Fin K.card, eK t = col then
      ⟨(Classical.choose h).val, lt_of_lt_of_le (Classical.choose h).isLt hK⟩
    else 0
  have hidxK_inj : ∀ col1 ∈ K, ∀ col2 ∈ K, idxK col1 = idxK col2 → col1 = col2 := by
    intro col1 h1 col2 h2 heq
    have hr1 : ∃ t : Fin K.card, eK t = col1 := by
      have : col1 ∈ Set.range eK := by rw [Finset.range_orderEmbOfFin]; exact mem_coe.mpr h1
      exact this
    have hr2 : ∃ t : Fin K.card, eK t = col2 := by
      have : col2 ∈ Set.range eK := by rw [Finset.range_orderEmbOfFin]; exact mem_coe.mpr h2
      exact this
    dsimp [idxK] at heq
    rw [dite_true' hr1, dite_true' hr2] at heq
    have ht : Classical.choose hr1 = Classical.choose hr2 := Fin.ext (Fin.mk.inj heq)
    rw [← Classical.choose_spec hr1, ← Classical.choose_spec hr2, ht]
  let f : Fin 62 → Fin 62 → Fin 4 := fun i j =>
    if i < j then idxK (c (eV i) (eV j))
    else if j < i then idxK (c (eV j) (eV i))
    else 0
  have hf_symm : ∀ i j : Fin 62, f i j = f j i := by
    intro i j
    dsimp [f]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_true' hij, ite_false' (lt_asymm hij), ite_true' hij]
    · simp
    · rw [ite_false' (lt_asymm hji), ite_true' hji, ite_true' hji]
  have hf_lt : ∀ {i j : Fin 62}, i < j → f i j = idxK (c (eV i) (eV j)) := by
    intro i j hij; dsimp [f]; rw [ite_true' hij]
  have hord3 : ∀ {a b d : Fin 62}, a < b → b < d →
      f a b = f b d → f a b = f a d → False := by
    intro a b d hab hbd h1 h2
    have hlt_ab : eV a < eV b := eV.strictMono hab
    have hlt_bd : eV b < eV d := eV.strictMono hbd
    have hlt_ad : eV a < eV d := hlt_ab.trans hlt_bd
    rw [hf_lt hab, hf_lt hbd] at h1
    rw [hf_lt hab, hf_lt (hab.trans hbd)] at h2
    have hc1 := hidxK_inj _ (hc _ (heV_mem a) _ (heV_mem b) hlt_ab)
      _ (hc _ (heV_mem b) _ (heV_mem d) hlt_bd) h1
    have hc2 := hidxK_inj _ (hc _ (heV_mem a) _ (heV_mem b) hlt_ab)
      _ (hc _ (heV_mem a) _ (heV_mem d) hlt_ad) h2
    exact hno ⟨eV a, heV_mem a, eV b, heV_mem b, eV d, heV_mem d, hlt_ab, hlt_bd, hc1, hc2⟩
  refine no_symTriangleFree4_62 f ⟨hf_symm, fun x y z hxy hyz hxz ⟨h1, h2⟩ => ?_⟩
  rcases lt_or_gt_of_ne hxy with hxy' | hyx' <;>
  rcases lt_or_gt_of_ne hyz with hyz' | hzy' <;>
  rcases lt_or_gt_of_ne hxz with hxz' | hzx'
  · exact hord3 hxy' hyz' h1 h2
  · exact absurd (hxy'.trans hyz') (lt_asymm hzx')
  · exact hord3 hxz' hzy' (by rw [← h2, hf_symm z y, h1]) h2.symm
  · exact hord3 hzx' hxy' (by rw [hf_symm z x]; exact h2.symm)
      (by rw [hf_symm z x, hf_symm z y, ← h2, h1])
  · exact hord3 hyx' hxz' (by rw [hf_symm y x, ← h2]) (by rw [hf_symm y x, h1])
  · exact hord3 hyz' hzx' (by rw [← h1, hf_symm z x, h2]) (by rw [← h1, hf_symm x y])
  · exact absurd (hyx'.trans hxz') (lt_asymm hzy')
  · exact hord3 hzy' hyx' (by rw [hf_symm z y, hf_symm y x]; exact h1.symm)
      (by rw [hf_symm z y, ← h1, hf_symm z x, h2])

/-- **`ERProperty 5 61`** (the property of Eliahou–Revuelta, Definition 5.1): every sequence of positive integers of length `61`
and average at most `5` has Schur degree `sdeg(Â) ≥ 5`. The proof does not use the average
bound: the block sums of any `61` positive integers are not covered by `4` sum-free sets, by
`triangleRamsey_four_62` (`61 = 62 − 1`). -/
theorem erProperty_five_61 : ERProperty 5 61 := by
  intro A hlen _ _
  exact le_sdeg_of_forall_not_covered fun _ _ hq =>
    not_coveredBySumFree_blockSums triangleRamsey_four_62 (by omega) (by omega)

/-- **`L(5) ≤ 61`** (`erL 5 ≤ 61`), from Proposition 5.3 of Eliahou–Revuelta
(`L(n) ≤ R_{n−1}(3) − 1`) with `triangleRamsey_four_62`; no SAT/LRAT certificate is used. -/
theorem erL_five_le_61 : erL 5 ≤ 61 :=
  Nat.sInf_le ⟨by decide, erProperty_five_61⟩

end ClassicalSchur
