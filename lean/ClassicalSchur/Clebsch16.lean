/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.Clebsch16.Trees

@[expose] public section

/-!
# Classification of triangle-free 3-colourings of `K_16` and `K_15`

Proves, purely in the Lean kernel with standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`) and zero external SAT/LRAT certificates:

1. **`clebschU16_symmTriangleFree` & `clebschT16_symmTriangleFree`**:
   Both Greenwood–Gleason's `GF(16)` colouring `clebschU16` and Kalbfleisch–Stanton's twisted
   colouring `clebschT16` are symmetric triangle-free 3-colourings of `K_16`.
2. **`tctSetCount_clebschU16` (`20`), `tctSetCount_clebschT16` (`4`), and
   `not_iso_clebschU16_clebschT16`**:
   `clebschU16` has `20` tricoloured tetrahedra while `clebschT16` has `4`, so they are not
   isomorphic even up to arbitrary permutations of vertices and colours.
3. **`clebschU16_vertexTransitive`, `clebschT16_vertexTransitive`, `clebschU16_colorSymm`, and
   `clebschT16_colorSymm`**:
   Both `clebschU16` and `clebschT16` are vertex-transitive under fixed-colour automorphisms and
   invariant up to vertex permutation under every `S_3` permutation of the three colours.
4. **`clebsch16_classification`** (Kalbfleisch–Stanton 1968):
   Every symmetric triangle-free 3-colouring `g` of `Fin 16` is fixed-colour vertex-isomorphic to
   either `clebschT16` or `clebschU16`.
5. **`no_mono_deficient_edge_15`, `clebsch15_extends`, and `clebsch15_embeds`**:
   In every symmetric triangle-free 3-colouring `g` of `Fin 15`, no two vertices sharing a
   degree-`4` deficient colour `q` can be joined by an edge of colour `q`; hence `g` extends to a
   symmetric triangle-free 3-colouring of `Fin 16` and embeds fixed-colour-preservingly into
   `clebschT16` or `clebschU16`.
-/

namespace ClassicalSchur.Clebsch16

open Finset

/-! ### Basic properties, tricoloured tetrahedra, and symmetries of `clebschU16` and `clebschT16` -/

/-- `clebschU16` is a symmetric triangle-free 3-colouring of `Fin 16`. -/
theorem clebschU16_symmTriangleFree : SymTriangleFree3 16 clebschU16 :=
  ⟨clebschU16_symm, by decide +kernel⟩

/-- `clebschT16` is a symmetric triangle-free 3-colouring of `Fin 16`. -/
theorem clebschT16_symmTriangleFree : SymTriangleFree3 16 clebschT16 :=
  ⟨clebschT16_symm, by decide +kernel⟩

/-- A 4-element subset `S ⊆ Fin 16` is a tricoloured tetrahedron (TCT) of `g` when its three pairs
of opposite edges carry the three distinct colours of `Fin 3`. -/
def isTCTSet (g : Fin 16 → Fin 16 → Fin 3) (S : Finset (Fin 16)) : Prop :=
  S.card = 4 ∧
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      g a b ≠ g a c ∧ g a b ≠ g a d ∧ g a c ≠ g a d ∧
      g c d = g a b ∧ g b d = g a c ∧ g b c = g a d

instance (g : Fin 16 → Fin 16 → Fin 3) : DecidablePred (isTCTSet g) :=
  fun _ => by unfold isTCTSet; infer_instance

/-- The number of 4-element tricoloured tetrahedra of `g` in `Fin 16`. -/
def tctSetCount (g : Fin 16 → Fin 16 → Fin 3) : ℕ :=
  (((univ : Finset (Fin 16)).powersetCard 4).filter (isTCTSet g)).card

/-- The least vertex of `S` as a natural number (`0` for `S = ∅`). -/
private def firstIdx (S : Finset (Fin 16)) : ℕ :=
  if h : S.Nonempty then (S.min' h : ℕ) else 0

/-- The number of tricoloured tetrahedra of `g` in `Fin 16` whose least vertex is `i`. -/
private def tctPart (g : Fin 16 → Fin 16 → Fin 3) (i : ℕ) : ℕ :=
  ((((univ : Finset (Fin 16)).powersetCard 4).filter (fun S => firstIdx S = i)).filter
    (isTCTSet g)).card

/-- `tctSetCount` is the sum of the counts by least vertex. -/
private theorem tctSetCount_eq_sum_parts (g : Fin 16 → Fin 16 → Fin 3) :
    tctSetCount g = ∑ i ∈ range 16, tctPart g i := by
  unfold tctSetCount tctPart
  rw [Finset.card_eq_sum_card_fiberwise (f := firstIdx) (t := range 16) ?_]
  · exact Finset.sum_congr rfl fun i _ => congrArg Finset.card (Finset.filter_comm _ _ _)
  · intro S _
    show firstIdx S ∈ range 16
    rw [mem_range]
    unfold firstIdx
    split_ifs with h
    · exact (S.min' h).isLt
    · norm_num

/-- If the counts by least vertex are the entries of `L`, then `tctSetCount g` is their sum.
Splitting the count keeps each kernel evaluation small. -/
private theorem tctSetCount_of_parts (g : Fin 16 → Fin 16 → Fin 3) (L : List ℕ)
    (hL : ∀ i : Fin 16, tctPart g i = L.getD i 0) :
    tctSetCount g = ∑ i ∈ range 16, L.getD i 0 := by
  rw [tctSetCount_eq_sum_parts]
  exact Finset.sum_congr rfl fun i hi => hL ⟨i, mem_range.mp hi⟩

set_option maxHeartbeats 1000000 in
theorem tctSetCount_clebschU16 : tctSetCount clebschU16 = 20 := by
  have p0 : tctPart clebschU16 0 = 5 := by decide +kernel
  have p1 : tctPart clebschU16 1 = 4 := by decide +kernel
  have p2 : tctPart clebschU16 2 = 3 := by decide +kernel
  have p3 : tctPart clebschU16 3 = 2 := by decide +kernel
  have p4 : tctPart clebschU16 4 = 2 := by decide +kernel
  have p5 : tctPart clebschU16 5 = 2 := by decide +kernel
  have p6 : tctPart clebschU16 6 = 0 := by decide +kernel
  have p7 : tctPart clebschU16 7 = 0 := by decide +kernel
  have p8 : tctPart clebschU16 8 = 1 := by decide +kernel
  have p9 : tctPart clebschU16 9 = 0 := by decide +kernel
  have p10 : tctPart clebschU16 10 = 1 := by decide +kernel
  have p11 : tctPart clebschU16 11 = 0 := by decide +kernel
  have p12 : tctPart clebschU16 12 = 0 := by decide +kernel
  have p13 : tctPart clebschU16 13 = 0 := by decide +kernel
  have p14 : tctPart clebschU16 14 = 0 := by decide +kernel
  have p15 : tctPart clebschU16 15 = 0 := by decide +kernel
  refine (tctSetCount_of_parts clebschU16 [5, 4, 3, 2, 2, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]
    (fun i => by fin_cases i; exacts [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15])).trans ?_
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem tctSetCount_clebschT16 : tctSetCount clebschT16 = 4 := by
  have p0 : tctPart clebschT16 0 = 1 := by decide +kernel
  have p1 : tctPart clebschT16 1 = 1 := by decide +kernel
  have p2 : tctPart clebschT16 2 = 0 := by decide +kernel
  have p3 : tctPart clebschT16 3 = 1 := by decide +kernel
  have p4 : tctPart clebschT16 4 = 0 := by decide +kernel
  have p5 : tctPart clebschT16 5 = 0 := by decide +kernel
  have p6 : tctPart clebschT16 6 = 0 := by decide +kernel
  have p7 : tctPart clebschT16 7 = 0 := by decide +kernel
  have p8 : tctPart clebschT16 8 = 1 := by decide +kernel
  have p9 : tctPart clebschT16 9 = 0 := by decide +kernel
  have p10 : tctPart clebschT16 10 = 0 := by decide +kernel
  have p11 : tctPart clebschT16 11 = 0 := by decide +kernel
  have p12 : tctPart clebschT16 12 = 0 := by decide +kernel
  have p13 : tctPart clebschT16 13 = 0 := by decide +kernel
  have p14 : tctPart clebschT16 14 = 0 := by decide +kernel
  have p15 : tctPart clebschT16 15 = 0 := by decide +kernel
  refine (tctSetCount_of_parts clebschT16 [1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
    (fun i => by fin_cases i; exacts [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15])).trans ?_
  decide +kernel

/-- Tricoloured tetrahedron count is invariant under vertex and colour permutations. -/
theorem tctSetCount_eq_of_iso {g₁ g₂ : Fin 16 → Fin 16 → Fin 3}
    (σ : Equiv.Perm (Fin 16)) (π : Equiv.Perm (Fin 3))
    (hiso : ∀ x y : Fin 16, x ≠ y → π (g₁ (σ x) (σ y)) = g₂ x y) :
    tctSetCount g₁ = tctSetCount g₂ := by
  unfold tctSetCount
  refine card_bij (fun S _ => S.map σ.symm.toEmbedding) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hpow, htct⟩ := mem_filter.mp hS
    have hcard4 : S.card = 4 := (mem_powersetCard.mp hpow).2
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [hcard4]⟩, ?_⟩
    refine ⟨by simp [hcard4], ?_⟩
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    rw [mem_map_equiv] at ha hb hc hd
    have h1 := htct.2 (σ a) ha (σ b) hb (σ c) hc (σ d) hd
      (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne had)
      (σ.injective.ne hbc) (σ.injective.ne hbd) (σ.injective.ne hcd)
    rw [← hiso a b hab, ← hiso a c hac, ← hiso a d had,
        ← hiso c d hcd, ← hiso b d hbd, ← hiso b c hbc]
    exact ⟨π.injective.ne h1.1, π.injective.ne h1.2.1, π.injective.ne h1.2.2.1,
      congrArg π h1.2.2.2.1, congrArg π h1.2.2.2.2.1, congrArg π h1.2.2.2.2.2⟩
  · intro S₁ _ S₂ _ h
    ext x
    have := congrArg (fun T => σ.symm x ∈ T) h
    simpa [mem_map_equiv] using this
  · intro T hT
    obtain ⟨hpow, htct⟩ := mem_filter.mp hT
    have hcard4 : T.card = 4 := (mem_powersetCard.mp hpow).2
    refine ⟨T.map σ.toEmbedding, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [hcard4]⟩, ?_⟩, ?_⟩
    · refine ⟨by simp [hcard4], ?_⟩
      intro a ha b hb c hc d hd hab hac had hbc hbd hcd
      rw [mem_map_equiv] at ha hb hc hd
      have hne_ab : σ.symm a ≠ σ.symm b := σ.symm.injective.ne hab
      have hne_ac : σ.symm a ≠ σ.symm c := σ.symm.injective.ne hac
      have hne_ad : σ.symm a ≠ σ.symm d := σ.symm.injective.ne had
      have hne_bc : σ.symm b ≠ σ.symm c := σ.symm.injective.ne hbc
      have hne_bd : σ.symm b ≠ σ.symm d := σ.symm.injective.ne hbd
      have hne_cd : σ.symm c ≠ σ.symm d := σ.symm.injective.ne hcd
      have h2 := htct.2 _ ha _ hb _ hc _ hd hne_ab hne_ac hne_ad hne_bc hne_bd hne_cd
      have e_ab : π (g₁ a b) = g₂ (σ.symm a) (σ.symm b) := by
        simpa using hiso (σ.symm a) (σ.symm b) hne_ab
      have e_ac : π (g₁ a c) = g₂ (σ.symm a) (σ.symm c) := by
        simpa using hiso (σ.symm a) (σ.symm c) hne_ac
      have e_ad : π (g₁ a d) = g₂ (σ.symm a) (σ.symm d) := by
        simpa using hiso (σ.symm a) (σ.symm d) hne_ad
      have e_cd : π (g₁ c d) = g₂ (σ.symm c) (σ.symm d) := by
        simpa using hiso (σ.symm c) (σ.symm d) hne_cd
      have e_bd : π (g₁ b d) = g₂ (σ.symm b) (σ.symm d) := by
        simpa using hiso (σ.symm b) (σ.symm d) hne_bd
      have e_bc : π (g₁ b c) = g₂ (σ.symm b) (σ.symm c) := by
        simpa using hiso (σ.symm b) (σ.symm c) hne_bc
      exact ⟨fun h => h2.1 (e_ab.symm.trans ((congrArg π h).trans e_ac)),
        fun h => h2.2.1 (e_ab.symm.trans ((congrArg π h).trans e_ad)),
        fun h => h2.2.2.1 (e_ac.symm.trans ((congrArg π h).trans e_ad)),
        π.injective (e_cd.trans (h2.2.2.2.1.trans e_ab.symm)),
        π.injective (e_bd.trans (h2.2.2.2.2.1.trans e_ac.symm)),
        π.injective (e_bc.trans (h2.2.2.2.2.2.trans e_ad.symm))⟩
    · ext x; simp [mem_map_equiv]

/-- `clebschU16` and `clebschT16` are not isomorphic under any vertex and colour permutations. -/
theorem not_iso_clebschU16_clebschT16 :
    ¬ ∃ (σ : Equiv.Perm (Fin 16)) (π : Equiv.Perm (Fin 3)),
      ∀ x y : Fin 16, x ≠ y → π (clebschU16 (σ x) (σ y)) = clebschT16 x y := by
  rintro ⟨σ, π, h⟩
  have heq := tctSetCount_eq_of_iso σ π h
  rw [tctSetCount_clebschU16, tctSetCount_clebschT16] at heq
  omega

/-! ### Witnessed vertex-transitivity and `S_3` colour-invariance -/

private def checkPerm16 (row : Array ℕ) : Bool :=
  row.size == 16 &&
  (List.range 16).all (fun i => decide (row.getD i 0 < 16)) &&
  (List.range 16).all (fun t => (List.range 16).any (fun i => row.getD i 0 == t))

private noncomputable def permOfRow (row : Array ℕ) (hok : checkPerm16 row = true) :
    Equiv.Perm (Fin 16) := by
  simp only [checkPerm16, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq] at hok
  let f : Fin 16 → Fin 16 := fun x => ⟨row.getD x.val 0, hok.1.2 x.val x.isLt⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨?_, rfl⟩)
  intro t
  obtain ⟨i, hi, hval⟩ := hok.2 t.val t.isLt
  exact ⟨⟨i, hi⟩, Fin.ext hval⟩

private theorem permOfRow_val (row : Array ℕ) (hok : checkPerm16 row = true) (x : Fin 16) :
    (permOfRow row hok x).val = row.getD x.val 0 := rfl

private def u16TransRows : Array (Array ℕ) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[1, 0, 2, 3, 4, 5, 7, 6, 14, 15, 13, 12, 11, 10, 8, 9],
  #[2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13],
  #[2, 3, 1, 0, 7, 6, 4, 5, 13, 12, 14, 15, 8, 9, 11, 10],
  #[4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11],
  #[4, 5, 7, 6, 1, 0, 2, 3, 11, 10, 8, 9, 14, 15, 13, 12],
  #[4, 11, 6, 9, 2, 13, 0, 15, 14, 1, 12, 3, 8, 7, 10, 5],
  #[2, 14, 5, 9, 11, 7, 12, 0, 10, 6, 13, 1, 3, 15, 4, 8],
  #[1, 9, 10, 2, 15, 7, 4, 12, 0, 8, 11, 3, 14, 6, 5, 13],
  #[4, 8, 3, 15, 13, 1, 10, 6, 12, 0, 11, 7, 5, 9, 2, 14],
  #[1, 11, 12, 6, 5, 15, 8, 2, 13, 7, 0, 10, 9, 3, 4, 14],
  #[2, 8, 5, 15, 12, 6, 11, 1, 13, 7, 10, 0, 3, 9, 4, 14],
  #[1, 11, 6, 12, 15, 5, 8, 2, 14, 4, 9, 3, 0, 10, 7, 13],
  #[2, 8, 15, 5, 6, 12, 11, 1, 14, 4, 3, 9, 10, 0, 7, 13],
  #[4, 8, 15, 3, 1, 13, 10, 6, 14, 2, 5, 9, 11, 7, 0, 12],
  #[1, 9, 2, 10, 7, 15, 4, 12, 13, 5, 14, 6, 11, 3, 8, 0]]

private def t16TransRows : Array (Array ℕ) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[1, 0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 3, 10, 4, 15, 14],
  #[1, 6, 0, 8, 13, 11, 2, 12, 7, 5, 9, 10, 3, 14, 15, 4],
  #[3, 12, 8, 0, 10, 14, 7, 6, 2, 15, 4, 13, 1, 11, 5, 9],
  #[4, 13, 15, 10, 0, 7, 14, 5, 9, 8, 3, 12, 11, 1, 6, 2],
  #[3, 8, 12, 14, 10, 0, 7, 4, 15, 2, 6, 1, 13, 9, 5, 11],
  #[6, 1, 2, 10, 14, 7, 0, 5, 11, 12, 3, 8, 9, 13, 4, 15],
  #[7, 8, 12, 6, 5, 4, 3, 0, 1, 13, 14, 15, 2, 9, 10, 11],
  #[8, 3, 7, 1, 9, 15, 12, 2, 0, 4, 13, 14, 6, 10, 11, 5],
  #[8, 7, 3, 15, 9, 1, 12, 13, 4, 0, 2, 6, 14, 5, 11, 10],
  #[7, 12, 8, 4, 5, 6, 3, 14, 13, 1, 0, 2, 15, 11, 10, 9],
  #[11, 5, 10, 15, 12, 1, 9, 13, 14, 6, 2, 0, 4, 7, 8, 3],
  #[11, 10, 5, 1, 12, 15, 9, 2, 6, 14, 13, 4, 0, 3, 8, 7],
  #[13, 4, 14, 12, 1, 9, 15, 8, 7, 5, 11, 10, 3, 0, 2, 6],
  #[14, 13, 15, 3, 6, 5, 4, 7, 12, 11, 10, 9, 8, 1, 0, 2],
  #[13, 14, 4, 9, 1, 12, 15, 11, 5, 7, 8, 3, 10, 6, 2, 0]]

private theorem u16Trans_ok :
    ∀ v : Fin 16,
      let row := u16TransRows.getD v.val #[]
      checkPerm16 row = true ∧ row.getD v.val 0 = 0 ∧
      ∀ x y : Fin 16, x ≠ y →
        clebschU16 (Fin.ofNat 16 (row.getD x.val 0)) (Fin.ofNat 16 (row.getD y.val 0)) =
          clebschU16 x y := by
  decide +kernel

private theorem t16Trans_ok :
    ∀ v : Fin 16,
      let row := t16TransRows.getD v.val #[]
      checkPerm16 row = true ∧ row.getD v.val 0 = 0 ∧
      ∀ x y : Fin 16, x ≠ y →
        clebschT16 (Fin.ofNat 16 (row.getD x.val 0)) (Fin.ofNat 16 (row.getD y.val 0)) =
          clebschT16 x y := by
  decide +kernel

/-- `clebschU16` is vertex-transitive under fixed-colour automorphisms. -/
theorem clebschU16_vertexTransitive (v : Fin 16) :
    ∃ σ : Equiv.Perm (Fin 16), σ v = 0 ∧
      ∀ x y : Fin 16, x ≠ y → clebschU16 (σ x) (σ y) = clebschU16 x y := by
  obtain ⟨hp, hv0, hcol⟩ := u16Trans_ok v
  refine ⟨permOfRow _ hp, Fin.ext (by rw [permOfRow_val]; exact hv0), fun x y hxy => ?_⟩
  have h1 : permOfRow (u16TransRows.getD v.val #[]) hp x =
      Fin.ofNat 16 ((u16TransRows.getD v.val #[]).getD x.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp x).isLt).symm)
  have h2 : permOfRow (u16TransRows.getD v.val #[]) hp y =
      Fin.ofNat 16 ((u16TransRows.getD v.val #[]).getD y.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp y).isLt).symm)
  rw [h1, h2]
  exact hcol x y hxy

/-- `clebschT16` is vertex-transitive under fixed-colour automorphisms. -/
theorem clebschT16_vertexTransitive (v : Fin 16) :
    ∃ σ : Equiv.Perm (Fin 16), σ v = 0 ∧
      ∀ x y : Fin 16, x ≠ y → clebschT16 (σ x) (σ y) = clebschT16 x y := by
  obtain ⟨hp, hv0, hcol⟩ := t16Trans_ok v
  refine ⟨permOfRow _ hp, Fin.ext (by rw [permOfRow_val]; exact hv0), fun x y hxy => ?_⟩
  have h1 : permOfRow (t16TransRows.getD v.val #[]) hp x =
      Fin.ofNat 16 ((t16TransRows.getD v.val #[]).getD x.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp x).isLt).symm)
  have h2 : permOfRow (t16TransRows.getD v.val #[]) hp y =
      Fin.ofNat 16 ((t16TransRows.getD v.val #[]).getD y.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp y).isLt).symm)
  rw [h1, h2]
  exact hcol x y hxy

private def u16ColRows : Array (Array ℕ) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[0, 1, 4, 5, 3, 2, 7, 6, 12, 13, 8, 9, 15, 14, 11, 10],
  #[0, 2, 8, 10, 6, 4, 14, 12, 11, 9, 3, 1, 13, 15, 5, 7],
  #[0, 2, 4, 6, 8, 10, 12, 14, 3, 1, 7, 5, 11, 9, 15, 13],
  #[0, 4, 8, 12, 3, 7, 11, 15, 6, 2, 14, 10, 5, 1, 13, 9],
  #[0, 4, 3, 7, 12, 8, 15, 11, 5, 1, 6, 2, 9, 13, 10, 14]]

private def t16ColRows : Array (Array ℕ) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  #[0, 3, 5, 2, 4, 1, 14, 13, 12, 11, 15, 8, 9, 10, 6, 7],
  #[0, 8, 9, 10, 6, 7, 4, 3, 2, 1, 5, 13, 15, 12, 14, 11],
  #[0, 7, 10, 8, 6, 9, 14, 11, 13, 15, 12, 1, 2, 3, 4, 5],
  #[0, 11, 12, 13, 14, 15, 4, 1, 3, 5, 2, 7, 10, 8, 6, 9],
  #[0, 13, 15, 12, 14, 11, 6, 8, 10, 7, 9, 3, 5, 2, 4, 1]]

private def s3Idx (π : Equiv.Perm (Fin 3)) : ℕ :=
  if π 0 = 0 then (if π 1 = 1 then 0 else 1)
  else if π 0 = 1 then (if π 1 = 0 then 2 else 3)
  else (if π 1 = 0 then 4 else 5)

private theorem u16Col_ok :
    ∀ π : Equiv.Perm (Fin 3),
      let row := u16ColRows.getD (s3Idx π) #[]
      checkPerm16 row = true ∧
      ∀ x y : Fin 16, x ≠ y →
        π (clebschU16 x y) =
          clebschU16 (Fin.ofNat 16 (row.getD x.val 0)) (Fin.ofNat 16 (row.getD y.val 0)) := by
  decide +kernel

private theorem t16Col_ok :
    ∀ π : Equiv.Perm (Fin 3),
      let row := t16ColRows.getD (s3Idx π) #[]
      checkPerm16 row = true ∧
      ∀ x y : Fin 16, x ≠ y →
        π (clebschT16 x y) =
          clebschT16 (Fin.ofNat 16 (row.getD x.val 0)) (Fin.ofNat 16 (row.getD y.val 0)) := by
  decide +kernel

/-- Every `S_3` permutation of the three colours of `clebschU16` is realized by a vertex
permutation. -/
theorem clebschU16_colorSymm (π : Equiv.Perm (Fin 3)) :
    ∃ σ : Equiv.Perm (Fin 16),
      ∀ x y : Fin 16, x ≠ y → π (clebschU16 x y) = clebschU16 (σ x) (σ y) := by
  obtain ⟨hp, hcol⟩ := u16Col_ok π
  refine ⟨permOfRow _ hp, fun x y hxy => ?_⟩
  have h1 : permOfRow (u16ColRows.getD (s3Idx π) #[]) hp x =
      Fin.ofNat 16 ((u16ColRows.getD (s3Idx π) #[]).getD x.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp x).isLt).symm)
  have h2 : permOfRow (u16ColRows.getD (s3Idx π) #[]) hp y =
      Fin.ofNat 16 ((u16ColRows.getD (s3Idx π) #[]).getD y.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp y).isLt).symm)
  rw [h1, h2]
  exact hcol x y hxy

/-- Every `S_3` permutation of the three colours of `clebschT16` is realized by a vertex
permutation. -/
theorem clebschT16_colorSymm (π : Equiv.Perm (Fin 3)) :
    ∃ σ : Equiv.Perm (Fin 16),
      ∀ x y : Fin 16, x ≠ y → π (clebschT16 x y) = clebschT16 (σ x) (σ y) := by
  obtain ⟨hp, hcol⟩ := t16Col_ok π
  refine ⟨permOfRow _ hp, fun x y hxy => ?_⟩
  have h1 : permOfRow (t16ColRows.getD (s3Idx π) #[]) hp x =
      Fin.ofNat 16 ((t16ColRows.getD (s3Idx π) #[]).getD x.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp x).isLt).symm)
  have h2 : permOfRow (t16ColRows.getD (s3Idx π) #[]) hp y =
      Fin.ofNat 16 ((t16ColRows.getD (s3Idx π) #[]).getD y.val 0) :=
    Fin.ext (by rw [permOfRow_val]; exact (Nat.mod_eq_of_lt (permOfRow _ hp y).isLt).symm)
  rw [h1, h2]
  exact hcol x y hxy

/-! ### Finite pentagon, dihedral, and block-permutation helpers -/

theorem SymTriangleFree3.comp_perm {n : ℕ} {g : Fin n → Fin n → Fin 3}
    (hg : SymTriangleFree3 n g) (σ : Equiv.Perm (Fin n)) :
    SymTriangleFree3 n (fun x y => g (σ x) (σ y)) :=
  ⟨fun x y => hg.1 (σ x) (σ y),
   fun x y z hxy hyz hxz => hg.2 (σ x) (σ y) (σ z)
     (σ.injective.ne hxy) (σ.injective.ne hyz) (σ.injective.ne hxz)⟩

theorem SymTriangleFree3.comp_colorPerm {n : ℕ} {g : Fin n → Fin n → Fin 3}
    (hg : SymTriangleFree3 n g) (π : Equiv.Perm (Fin 3)) :
    SymTriangleFree3 n (fun x y => π (g x y)) :=
  ⟨fun x y => congrArg π (hg.1 x y),
   fun x y z hxy hyz hxz ⟨h1, h2⟩ => hg.2 x y z hxy hyz hxz ⟨π.injective h1, π.injective h2⟩⟩

private theorem fin3_eq_of_ne_beq :
    ∀ (q1 q2 bad t : Fin 3), bad ≠ t → q1 ≠ bad → q2 ≠ bad → (q1 == t) = (q2 == t) → q1 = q2 := by
  decide

private theorem fin3_ite_of_ne_beq :
    ∀ (q bad t e : Fin 3) (b : Bool),
      bad ≠ t → bad ≠ e → t ≠ e → q ≠ bad → (q == t) = b → q = (if b then t else e) := by
  intro q bad t e b
  cases b
  · change bad ≠ t → bad ≠ e → t ≠ e → q ≠ bad → (q == t) = false → q = e
    revert q bad t e; decide
  · change bad ≠ t → bad ≠ e → t ≠ e → q ≠ bad → (q == t) = true → q = t
    revert q bad t e; decide

private theorem fin3_bne_zero_of_ne :
    ∀ q : Fin 3, q ≠ 0 → (q.val != 0) = true := by
  decide

private theorem swap12_ne_zero :
    ∀ q : Fin 3, q ≠ 0 → Equiv.swap (1 : Fin 3) 2 q ≠ 0 := by
  decide

private theorem fin3_eq_one_of_ne0_nbeq2 :
    ∀ q : Fin 3, q ≠ 0 → (q == 2) = false → q = 1 := by
  decide

private theorem fin3_eq_two_of_beq2 :
    ∀ q : Fin 3, (q == 2) = true → q = 2 := by
  decide

private theorem ite_bool_true {α : Sort _} {b : Bool} {t e : α} (h : b = true) :
    (if b then t else e) = t := by
  rw [h]; rfl

private theorem ite_bool_false {α : Sort _} {b : Bool} {t e : α} (h : ¬ (b = true)) :
    (if b then t else e) = e := by
  cases b
  · rfl
  · exact (h rfl).elim

private theorem dite_true' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : P) :
    @dite α P inst t e = t h := by
  cases inst with
  | isFalse hn => exact (hn h).elim
  | isTrue hp => rfl

private theorem dite_false' {α : Sort _} {P : Prop} [inst : Decidable P]
    {t : P → α} {e : ¬ P → α} (h : ¬ P) :
    @dite α P inst t e = e h := by
  cases inst with
  | isFalse hn => rfl
  | isTrue hp => exact (h hp).elim

private def isCycleDist5 (i j : Fin 5) : Bool :=
  Nat.dist i.val j.val == 1 || Nat.dist i.val j.val == 4

private def pairs10 : Array (Fin 5 × Fin 5) :=
  #[(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4)]

private def idx10 (i j : Fin 5) : Fin 10 :=
  Fin.ofNat 10 (edgeIdx i.val j.val)

private theorem pairs10_idx10 :
    ∀ i j : Fin 5, i ≠ j →
      let p := pairs10.getD (idx10 i j).val (0, 0)
      (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i) := by
  decide +kernel

private theorem pentagon_perm_code :
    ∀ f : Fin 10 → Bool,
      (∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
        ¬ (f (idx10 a b) = f (idx10 b c) ∧ f (idx10 a b) = f (idx10 a c))) →
      ∃ τ : Equiv.Perm (Fin 5),
        ∀ i j : Fin 5, i ≠ j → f (idx10 (τ i) (τ j)) = isCycleDist5 i j := by
  decide +kernel

/-- Every symmetric triangle-free 2-colouring of `Fin 5` is isomorphic to the 5-cycle. -/
private theorem pentagon_perm {h : Fin 5 → Fin 5 → Bool}
    (hsym : ∀ i j, h i j = h j i)
    (htri : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c → ¬ (h a b = h b c ∧ h a b = h a c)) :
    ∃ τ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≠ j → h (τ i) (τ j) = isCycleDist5 i j := by
  let f : Fin 10 → Bool := fun k => let p := pairs10.getD k.val (0, 0); h p.1 p.2
  have hf : ∀ i j : Fin 5, i ≠ j → f (idx10 i j) = h i j := by
    intro i j hij
    rcases pairs10_idx10 i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [f]; rw [h1, h2]
    · dsimp only [f]; rw [h1, h2, hsym]
  obtain ⟨τ, hτ⟩ := pentagon_perm_code f (fun a b c hab hbc hac => by
    rw [hf a b hab, hf b c hbc, hf a c hac]; exact htri a b c hab hbc hac)
  exact ⟨τ, fun i j hij => by rw [← hf (τ i) (τ j) (τ.injective.ne hij), hτ i j hij]⟩

private theorem c5_indep_card_le_two :
    ∀ S : Finset (Fin 5),
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → isCycleDist5 x y = false) → S.card ≤ 2 := by
  decide +kernel

private theorem dihedral5_two :
    ∀ S : Finset (Fin 5), S.card = 2 →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → isCycleDist5 x y = false) →
      ∃ δ : Equiv.Perm (Fin 5),
        (∀ i j : Fin 5, i ≠ j → isCycleDist5 (δ i) (δ j) = isCycleDist5 i j) ∧
        ∀ i : Fin 5, δ i ∈ S ↔ (i = 0 ∨ i = 2) := by
  decide +kernel

private theorem dihedral5_one :
    ∀ S : Finset (Fin 5), S.card = 1 →
      ∃ δ : Equiv.Perm (Fin 5),
        (∀ i j : Fin 5, i ≠ j → isCycleDist5 (δ i) (δ j) = isCycleDist5 i j) ∧
        ∀ i : Fin 5, δ i ∈ S ↔ i = 0 := by
  decide +kernel

private def pairs3 : Array (Fin 3 × Fin 3) := #[(0, 1), (0, 2), (1, 2)]

private def idx3 (i j : Fin 3) : Fin 3 :=
  Fin.ofNat 3 (edgeIdx i.val j.val)

private theorem pairs3_idx3 :
    ∀ i j : Fin 3, i ≠ j →
      let p := pairs3.getD (idx3 i j).val (0, 0)
      (p.1 = i ∧ p.2 = j) ∨ (p.1 = j ∧ p.2 = i) := by
  decide +kernel

private theorem tri3_perm_code :
    ∀ f : Fin 3 → Bool,
      ¬ (f 0 = f 1 ∧ f 0 = f 2) →
      ∃ τ : Equiv.Perm (Fin 3),
        f (idx3 (τ 0) (τ 1)) = false ∧ f (idx3 (τ 0) (τ 2)) = true := by
  decide +kernel

private theorem tri3_perm {h : Fin 3 → Fin 3 → Bool}
    (hsym : ∀ i j, h i j = h j i)
    (htri : ¬ (h 0 1 = h 1 2 ∧ h 0 1 = h 0 2)) :
    ∃ τ : Equiv.Perm (Fin 3), h (τ 0) (τ 1) = false ∧ h (τ 0) (τ 2) = true := by
  let f : Fin 3 → Bool := fun k => let p := pairs3.getD k.val (0, 0); h p.1 p.2
  have hf : ∀ i j : Fin 3, i ≠ j → f (idx3 i j) = h i j := by
    intro i j hij
    rcases pairs3_idx3 i j hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · dsimp only [f]; rw [h1, h2]
    · dsimp only [f]; rw [h1, h2, hsym]
  have hno : ¬ (f 0 = f 1 ∧ f 0 = f 2) := by
    have e0 : f 0 = h 0 1 := hf 0 1 (by decide)
    have e1 : f 1 = h 0 2 := hf 0 2 (by decide)
    have e2 : f 2 = h 1 2 := hf 1 2 (by decide)
    rw [e0, e1, e2]
    rintro ⟨h1, h2⟩; exact htri ⟨h2, h1⟩
  obtain ⟨τ, h01, h02⟩ := tri3_perm_code f hno
  refine ⟨τ, ?_, ?_⟩
  · rw [← hf (τ 0) (τ 1) (τ.injective.ne (by decide))]; exact h01
  · rw [← hf (τ 0) (τ 2) (τ.injective.ne (by decide))]; exact h02

private def liftPermFun {n m : ℕ} (off : ℕ) (_hoff : off + m ≤ n)
    (τ : Fin m → Fin m) (x : Fin n) : Fin n :=
  if _ : off ≤ x.val ∧ x.val < off + m then
    ⟨off + (τ ⟨x.val - off, by omega⟩).val, by
      have := (τ ⟨x.val - off, by omega⟩).isLt; omega⟩
  else x

private theorem liftPermFun_inside {n m : ℕ} (off : ℕ) (hoff : off + m ≤ n)
    (τ : Fin m → Fin m) (i : Fin m) :
    liftPermFun off hoff τ ⟨off + i.val, by omega⟩ =
      ⟨off + (τ i).val, by have := (τ i).isLt; omega⟩ := by
  apply Fin.ext
  unfold liftPermFun
  rw [dite_true' ⟨by dsimp; omega, by dsimp; omega⟩]
  have harg : (⟨(⟨off + i.val, by omega⟩ : Fin n).val - off, by dsimp; omega⟩ : Fin m) = i :=
    Fin.ext (by dsimp; omega)
  dsimp
  rw [harg]

private theorem liftPermFun_outside {n m : ℕ} (off : ℕ) (hoff : off + m ≤ n)
    (τ : Fin m → Fin m) (x : Fin n) (hx : ¬ (off ≤ x.val ∧ x.val < off + m)) :
    liftPermFun off hoff τ x = x := by
  unfold liftPermFun
  exact dite_false' hx

/-- Lift a permutation `τ : Equiv.Perm (Fin m)` into the block `[off, off + m)` of `Fin n`. -/
private def liftPermBlock {n m : ℕ} (off : ℕ) (hoff : off + m ≤ n)
    (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) where
  toFun := liftPermFun off hoff τ
  invFun := liftPermFun off hoff τ.symm
  left_inv x := by
    by_cases hx : off ≤ x.val ∧ x.val < off + m
    · let i : Fin m := ⟨x.val - off, by omega⟩
      have hx_eq : x = ⟨off + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hx_eq, liftPermFun_inside off hoff τ i, liftPermFun_inside off hoff τ.symm (τ i)]
      ext; simp [τ.symm_apply_apply]
    · rw [liftPermFun_outside off hoff τ x hx, liftPermFun_outside off hoff τ.symm x hx]
  right_inv x := by
    by_cases hx : off ≤ x.val ∧ x.val < off + m
    · let i : Fin m := ⟨x.val - off, by omega⟩
      have hx_eq : x = ⟨off + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hx_eq, liftPermFun_inside off hoff τ.symm i, liftPermFun_inside off hoff τ (τ.symm i)]
      ext; simp [τ.apply_symm_apply]
    · rw [liftPermFun_outside off hoff τ.symm x hx, liftPermFun_outside off hoff τ x hx]

private theorem liftPermBlock_inside {n m : ℕ} (off : ℕ) (hoff : off + m ≤ n)
    (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermBlock off hoff τ ⟨off + i.val, by omega⟩ =
      ⟨off + (τ i).val, by have := (τ i).isLt; omega⟩ :=
  liftPermFun_inside off hoff τ i

private theorem liftPermBlock_outside {n m : ℕ} (off : ℕ) (hoff : off + m ≤ n)
    (τ : Equiv.Perm (Fin m)) (x : Fin n) (hx : ¬ (off ≤ x.val ∧ x.val < off + m)) :
    liftPermBlock off hoff τ x = x :=
  liftPermFun_outside off hoff τ x hx

/-! ### Normal-form equivalence for `initDom16` and `clebsch16_classification` -/

private def normal16Allow (x y : Fin 16) (q : Fin 3) : Bool :=
  if (x.val == 0 && (1 ≤ y.val && y.val ≤ 5)) || (y.val == 0 && (1 ≤ x.val && x.val ≤ 5)) then
    q.val == 0
  else if (x.val == 0 && (6 ≤ y.val && y.val ≤ 10)) || (y.val == 0 && (6 ≤ x.val && x.val ≤ 10)) then
    q.val == 1
  else if (x.val == 0 && (11 ≤ y.val && y.val ≤ 15)) || (y.val == 0 && (11 ≤ x.val && x.val ≤ 15)) then
    q.val == 2
  else if 1 ≤ x.val && x.val ≤ 5 && (1 ≤ y.val && y.val ≤ 5) then
    q.val == (if Nat.dist x.val y.val == 1 || Nat.dist x.val y.val == 4 then 1 else 2)
  else if 6 ≤ x.val && x.val ≤ 10 && (6 ≤ y.val && y.val ≤ 10) then
    q.val == (if Nat.dist x.val y.val == 1 || Nat.dist x.val y.val == 4 then 0 else 2)
  else if 11 ≤ x.val && x.val ≤ 15 && (11 ≤ y.val && y.val ≤ 15) then
    q.val == (if Nat.dist x.val y.val == 1 || Nat.dist x.val y.val == 4 then 0 else 1)
  else if (x.val == 1 && (6 ≤ y.val && y.val ≤ 10)) || (y.val == 1 && (6 ≤ x.val && x.val ≤ 10)) then
    let v := if x.val == 1 then y.val else x.val
    if v == 6 || v == 8 then q.val == 0 else q.val != 0
  else if (x.val == 1 && (11 ≤ y.val && y.val ≤ 15)) || (y.val == 1 && (11 ≤ x.val && x.val ≤ 15)) then
    let v := if x.val == 1 then y.val else x.val
    if v == 11 || v == 13 then q.val == 0 else q.val != 0
  else true

private theorem initDom16_hasBit_eq :
    ∀ x y : Fin 16, x ≠ y → ∀ q : Fin 3,
      initDom16.hasBit x.val y.val q.val = normal16Allow x y q := by
  decide +kernel

private theorem step1_perm16 {g : Fin 16 → Fin 16 → Fin 3} (hg : SymTriangleFree3 16 g) :
    ∃ (σ0 : Equiv.Perm (Fin 16)) (g1 : Fin 16 → Fin 16 → Fin 3),
      (∀ x y, g1 x y = g (σ0 x) (σ0 y)) ∧
      SymTriangleFree3 16 g1 ∧
      (∀ i : Fin 5, g1 0 ⟨1 + i.val, by omega⟩ = 0) ∧
      (∀ i : Fin 5, g1 0 ⟨6 + i.val, by omega⟩ = 1) ∧
      (∀ i : Fin 5, g1 0 ⟨11 + i.val, by omega⟩ = 2) := by
  let N (c : Fin 3) : Finset (Fin 16) := (univ : Finset (Fin 16)).filter fun y => y ≠ 0 ∧ g 0 y = c
  have hle0 : (N 0).card ≤ 5 := deg3_le_five hg 0 0
  have hle1 : (N 1).card ≤ 5 := deg3_le_five hg 0 1
  have hle2 : (N 2).card ≤ 5 := deg3_le_five hg 0 2
  have hsum0 : (N 0).card + (N 1).card + (N 2).card = 16 - 1 := sum_deg3_eq g 0
  have hN0 : (N 0).card = 5 := by omega
  have hN1 : (N 1).card = 5 := by omega
  have hN2 : (N 2).card = 5 := by omega
  let e0 := (N 0).orderEmbOfFin hN0
  let e1 := (N 1).orderEmbOfFin hN1
  let e2 := (N 2).orderEmbOfFin hN2
  let f0 : Fin 16 → Fin 16 := fun x =>
    if hx0 : x.val = 0 then 0
    else if hx5 : x.val ≤ 5 then e0 ⟨x.val - 1, by omega⟩
    else if hx10 : x.val ≤ 10 then e1 ⟨x.val - 6, by omega⟩
    else e2 ⟨x.val - 11, by omega⟩
  have hf0_surj : Function.Surjective f0 := by
    intro y
    by_cases hy0 : y = 0
    · refine ⟨0, ?_⟩; rw [hy0]; dsimp only [f0]; exact dite_true' rfl
    · generalize hgy : g 0 y = c
      fin_cases c
      · have hyN : y ∈ Set.range e0 := by
          rw [Finset.range_orderEmbOfFin]
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy0, hgy⟩)
        obtain ⟨i, rfl⟩ := hyN
        refine ⟨⟨1 + i.val, by omega⟩, ?_⟩
        dsimp only [f0]
        rw [dite_false' (by omega), dite_true' (by omega)]
        congr 1; ext; dsimp; omega
      · have hyN : y ∈ Set.range e1 := by
          rw [Finset.range_orderEmbOfFin]
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy0, hgy⟩)
        obtain ⟨i, rfl⟩ := hyN
        refine ⟨⟨6 + i.val, by omega⟩, ?_⟩
        dsimp only [f0]
        rw [dite_false' (by omega), dite_false' (by omega), dite_true' (by omega)]
        congr 1; ext; dsimp; omega
      · have hyN : y ∈ Set.range e2 := by
          rw [Finset.range_orderEmbOfFin]
          exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy0, hgy⟩)
        obtain ⟨i, rfl⟩ := hyN
        refine ⟨⟨11 + i.val, by omega⟩, ?_⟩
        dsimp only [f0]
        rw [dite_false' (by omega), dite_false' (by omega), dite_false' (by omega)]
        congr 1; ext; dsimp; omega
  let σ0 : Equiv.Perm (Fin 16) :=
    Equiv.ofBijective f0 ((Fintype.bijective_iff_surjective_and_card f0).mpr ⟨hf0_surj, rfl⟩)
  have h0 : σ0 0 = 0 := by
    change f0 0 = 0; dsimp only [f0]; exact dite_true' rfl
  refine ⟨σ0, fun x y => g (σ0 x) (σ0 y), fun _ _ => rfl, hg.comp_perm σ0, ?_, ?_, ?_⟩
  · intro i
    have hmem : e0 i ∈ N 0 := orderEmbOfFin_mem (N 0) hN0 i
    have hi : σ0 ⟨1 + i.val, by omega⟩ = e0 i := by
      change f0 ⟨1 + i.val, by omega⟩ = e0 i
      dsimp only [f0]
      rw [dite_false' (by omega), dite_true' (by omega)]
      congr 1; ext; dsimp; omega
    dsimp only; rw [h0, hi]; exact (mem_filter.mp hmem).2.2
  · intro i
    have hmem : e1 i ∈ N 1 := orderEmbOfFin_mem (N 1) hN1 i
    have hi : σ0 ⟨6 + i.val, by omega⟩ = e1 i := by
      change f0 ⟨6 + i.val, by omega⟩ = e1 i
      dsimp only [f0]
      rw [dite_false' (by omega), dite_false' (by omega), dite_true' (by omega)]
      congr 1; ext; dsimp; omega
    dsimp only; rw [h0, hi]; exact (mem_filter.mp hmem).2.2
  · intro i
    have hmem : e2 i ∈ N 2 := orderEmbOfFin_mem (N 2) hN2 i
    have hi : σ0 ⟨11 + i.val, by omega⟩ = e2 i := by
      change f0 ⟨11 + i.val, by omega⟩ = e2 i
      dsimp only [f0]
      rw [dite_false' (by omega), dite_false' (by omega), dite_false' (by omega)]
      congr 1; ext; dsimp; omega
    dsimp only; rw [h0, hi]; exact (mem_filter.mp hmem).2.2

private theorem step2_perm16 {g1 : Fin 16 → Fin 16 → Fin 3} (hg1 : SymTriangleFree3 16 g1)
    (hg1_0 : ∀ i : Fin 5, g1 0 ⟨1 + i.val, by omega⟩ = 0)
    (hg1_1 : ∀ i : Fin 5, g1 0 ⟨6 + i.val, by omega⟩ = 1)
    (hg1_2 : ∀ i : Fin 5, g1 0 ⟨11 + i.val, by omega⟩ = 2) :
    ∃ (σ1 : Equiv.Perm (Fin 16)) (g2 : Fin 16 → Fin 16 → Fin 3),
      (∀ x y, g2 x y = g1 (σ1 x) (σ1 y)) ∧
      SymTriangleFree3 16 g2 ∧
      (∀ i : Fin 5, g2 0 ⟨1 + i.val, by omega⟩ = 0) ∧
      (∀ i : Fin 5, g2 0 ⟨6 + i.val, by omega⟩ = 1) ∧
      (∀ i : Fin 5, g2 0 ⟨11 + i.val, by omega⟩ = 2) ∧
      (∀ i j : Fin 5, i ≠ j → g2 ⟨1 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩ =
        if isCycleDist5 i j then 1 else 2) ∧
      (∀ i j : Fin 5, i ≠ j → g2 ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ =
        if isCycleDist5 i j then 0 else 2) ∧
      (∀ i j : Fin 5, i ≠ j → g2 ⟨11 + i.val, by omega⟩ ⟨11 + j.val, by omega⟩ =
        if isCycleDist5 i j then 0 else 1) := by
  have hne0_b0 : ∀ i j : Fin 5, i ≠ j → g1 ⟨1 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩ ≠ 0 := by
    intro i j hij hcol
    exact hg1.2 0 ⟨1 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      ⟨(hg1_0 i).trans hcol.symm, (hg1_0 i).trans (hg1_0 j).symm⟩
  have hne1_b1 : ∀ i j : Fin 5, i ≠ j → g1 ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ ≠ 1 := by
    intro i j hij hcol
    exact hg1.2 0 ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      ⟨(hg1_1 i).trans hcol.symm, (hg1_1 i).trans (hg1_1 j).symm⟩
  have hne2_b2 : ∀ i j : Fin 5, i ≠ j → g1 ⟨11 + i.val, by omega⟩ ⟨11 + j.val, by omega⟩ ≠ 2 := by
    intro i j hij hcol
    exact hg1.2 0 ⟨11 + i.val, by omega⟩ ⟨11 + j.val, by omega⟩
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      ⟨(hg1_2 i).trans hcol.symm, (hg1_2 i).trans (hg1_2 j).symm⟩
  obtain ⟨τ0, hτ0⟩ := pentagon_perm
    (h := fun i j => g1 ⟨1 + i.val, by omega⟩ ⟨1 + j.val, by omega⟩ == 1)
    (fun i j => by rw [hg1.1])
    (fun a b c hab hbc hac ⟨e12, e13⟩ =>
      hg1.2 _ _ _
        (fun e => hab (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hbc (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hac (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        ⟨fin3_eq_of_ne_beq _ _ 0 1 (by decide) (hne0_b0 a b hab) (hne0_b0 b c hbc) e12,
         fin3_eq_of_ne_beq _ _ 0 1 (by decide) (hne0_b0 a b hab) (hne0_b0 a c hac) e13⟩)
  obtain ⟨τ1, hτ1⟩ := pentagon_perm
    (h := fun i j => g1 ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩ == 0)
    (fun i j => by rw [hg1.1])
    (fun a b c hab hbc hac ⟨e12, e13⟩ =>
      hg1.2 _ _ _
        (fun e => hab (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hbc (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hac (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        ⟨fin3_eq_of_ne_beq _ _ 1 0 (by decide) (hne1_b1 a b hab) (hne1_b1 b c hbc) e12,
         fin3_eq_of_ne_beq _ _ 1 0 (by decide) (hne1_b1 a b hab) (hne1_b1 a c hac) e13⟩)
  obtain ⟨τ2, hτ2⟩ := pentagon_perm
    (h := fun i j => g1 ⟨11 + i.val, by omega⟩ ⟨11 + j.val, by omega⟩ == 0)
    (fun i j => by rw [hg1.1])
    (fun a b c hab hbc hac ⟨e12, e13⟩ =>
      hg1.2 _ _ _
        (fun e => hab (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hbc (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hac (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        ⟨fin3_eq_of_ne_beq _ _ 2 0 (by decide) (hne2_b2 a b hab) (hne2_b2 b c hbc) e12,
         fin3_eq_of_ne_beq _ _ 2 0 (by decide) (hne2_b2 a b hab) (hne2_b2 a c hac) e13⟩)
  let σ1 : Equiv.Perm (Fin 16) :=
    (liftPermBlock 1 (by decide) τ0).trans
      ((liftPermBlock 6 (by decide) τ1).trans (liftPermBlock 11 (by decide) τ2))
  have hσ1_0 : σ1 0 = 0 := by
    dsimp [σ1]
    rw [liftPermBlock_outside 1 _ _ 0 (by omega),
        liftPermBlock_outside 6 _ _ 0 (by omega),
        liftPermBlock_outside 11 _ _ 0 (by omega)]
  have hσ1_b0 : ∀ i : Fin 5, σ1 ⟨1 + i.val, by omega⟩ = ⟨1 + (τ0 i).val, by have := (τ0 i).isLt; omega⟩ := by
    intro i; dsimp [σ1]
    rw [liftPermBlock_inside 1 _ τ0 i,
        liftPermBlock_outside 6 _ _ _ (by have := (τ0 i).isLt; dsimp; omega),
        liftPermBlock_outside 11 _ _ _ (by have := (τ0 i).isLt; dsimp; omega)]
  have hσ1_b1 : ∀ i : Fin 5, σ1 ⟨6 + i.val, by omega⟩ = ⟨6 + (τ1 i).val, by have := (τ1 i).isLt; omega⟩ := by
    intro i; dsimp [σ1]
    rw [liftPermBlock_outside 1 _ _ _ (by dsimp; omega),
        liftPermBlock_inside 6 _ τ1 i,
        liftPermBlock_outside 11 _ _ _ (by have := (τ1 i).isLt; dsimp; omega)]
  have hσ1_b2 : ∀ i : Fin 5, σ1 ⟨11 + i.val, by omega⟩ = ⟨11 + (τ2 i).val, by have := (τ2 i).isLt; omega⟩ := by
    intro i; dsimp [σ1]
    rw [liftPermBlock_outside 1 _ _ _ (by dsimp; omega),
        liftPermBlock_outside 6 _ _ _ (by dsimp; omega),
        liftPermBlock_inside 11 _ τ2 i]
  refine ⟨σ1, fun x y => g1 (σ1 x) (σ1 y), fun _ _ => rfl, hg1.comp_perm σ1,
    fun i => by dsimp only; rw [hσ1_0, hσ1_b0]; exact hg1_0 (τ0 i),
    fun i => by dsimp only; rw [hσ1_0, hσ1_b1]; exact hg1_1 (τ1 i),
    fun i => by dsimp only; rw [hσ1_0, hσ1_b2]; exact hg1_2 (τ2 i),
    ?_, ?_, ?_⟩
  · intro i j hij; dsimp only; rw [hσ1_b0, hσ1_b0]
    exact fin3_ite_of_ne_beq _ 0 1 2 (isCycleDist5 i j) (by decide) (by decide) (by decide)
      (hne0_b0 (τ0 i) (τ0 j) (τ0.injective.ne hij)) (hτ0 i j hij)
  · intro i j hij; dsimp only; rw [hσ1_b1, hσ1_b1]
    exact fin3_ite_of_ne_beq _ 1 0 2 (isCycleDist5 i j) (by decide) (by decide) (by decide)
      (hne1_b1 (τ1 i) (τ1 j) (τ1.injective.ne hij)) (hτ1 i j hij)
  · intro i j hij; dsimp only; rw [hσ1_b2, hσ1_b2]
    exact fin3_ite_of_ne_beq _ 2 0 1 (isCycleDist5 i j) (by decide) (by decide) (by decide)
      (hne2_b2 (τ2 i) (τ2 j) (τ2.injective.ne hij)) (hτ2 i j hij)

/-- Every symmetric triangle-free 3-colouring of `Fin 16` can be permuted into `initDom16`. -/
private theorem exists_perm_satisfies_initDom16 {g : Fin 16 → Fin 16 → Fin 3}
    (hg : SymTriangleFree3 16 g) :
    ∃ σ : Equiv.Perm (Fin 16), SatisfiesDom 16 initDom16 (fun x y => g (σ x) (σ y)) := by
  obtain ⟨σ0, g1, hg1_def, hg1, hg1_0, hg1_1, hg1_2⟩ := step1_perm16 hg
  obtain ⟨σ1, g2, hg2_def, hg2, hg2_0, hg2_1, hg2_2, hg2_c0, hg2_c1, hg2_c2⟩ :=
    step2_perm16 hg1 hg1_0 hg1_1 hg1_2
  -- Step 3: Dihedral normalization on `{6..10}` and `{11..15}` for vertex `1`'s colour-0 edges.
  let S1 : Finset (Fin 5) := (univ : Finset (Fin 5)).filter fun i => g2 1 ⟨6 + i.val, by omega⟩ = 0
  let S2 : Finset (Fin 5) := (univ : Finset (Fin 5)).filter fun i => g2 1 ⟨11 + i.val, by omega⟩ = 0
  have hS1_ind : ∀ i ∈ S1, ∀ j ∈ S1, i ≠ j → isCycleDist5 i j = false := by
    intro i hi j hj hij
    have hi0 := (mem_filter.mp hi).2
    have hj0 := (mem_filter.mp hj).2
    have hcol := hg2_c1 i j hij
    cases hcyc : isCycleDist5 i j
    · rfl
    · rw [hcyc, ite_bool_true rfl] at hcol
      exact (hg2.2 1 ⟨6 + i.val, by omega⟩ ⟨6 + j.val, by omega⟩
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        ⟨hi0.trans hcol.symm, hi0.trans hj0.symm⟩).elim
  have hS2_ind : ∀ i ∈ S2, ∀ j ∈ S2, i ≠ j → isCycleDist5 i j = false := by
    intro i hi j hj hij
    have hi0 := (mem_filter.mp hi).2
    have hj0 := (mem_filter.mp hj).2
    have hcol := hg2_c2 i j hij
    cases hcyc : isCycleDist5 i j
    · rfl
    · rw [hcyc, ite_bool_true rfl] at hcol
      exact (hg2.2 1 ⟨11 + i.val, by omega⟩ ⟨11 + j.val, by omega⟩
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        ⟨hi0.trans hcol.symm, hi0.trans hj0.symm⟩).elim
  have hS1_le : S1.card ≤ 2 := c5_indep_card_le_two S1 hS1_ind
  have hS2_le : S2.card ≤ 2 := c5_indep_card_le_two S2 hS2_ind
  have hdeg1_0 : ((univ : Finset (Fin 16)).filter fun y => y ≠ 1 ∧ g2 1 y = 0).card = 5 := by
    have d0 := deg3_le_five hg2 1 0
    have d1 := deg3_le_five hg2 1 1
    have d2 := deg3_le_five hg2 1 2
    have sm := sum_deg3_eq g2 1
    omega
  have hpart1 : ((univ : Finset (Fin 16)).filter fun y => y ≠ 1 ∧ g2 1 y = 0) =
      insert 0 (S1.image (fun i : Fin 5 => (⟨6 + i.val, by omega⟩ : Fin 16)) ∪
        S2.image (fun i : Fin 5 => (⟨11 + i.val, by omega⟩ : Fin 16))) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_image, S1, S2]
    constructor
    · rintro ⟨hne1, hgy⟩
      by_cases hy0 : y.val = 0
      · exact Or.inl (Fin.ext hy0)
      · by_cases hy5 : y.val ≤ 5
        · exfalso
          have hi : (⟨y.val - 1, by omega⟩ : Fin 5) ≠ 0 := by
            intro e; have := congrArg Fin.val e; dsimp at this
            exact hne1 (Fin.ext (by change y.val = 1; omega))
          have hc := hg2_c0 0 ⟨y.val - 1, by omega⟩ hi.symm
          have hy_eq : (⟨1 + (y.val - 1), by omega⟩ : Fin 16) = y := Fin.ext (by dsimp; omega)
          rw [show (⟨1 + (0 : Fin 5).val, by omega⟩ : Fin 16) = 1 from rfl, hy_eq] at hc
          rw [hgy] at hc
          cases hcb : isCycleDist5 0 ⟨y.val - 1, by omega⟩
          · rw [hcb] at hc; exact absurd hc (by decide)
          · rw [hcb] at hc; exact absurd hc (by decide)
        · by_cases hy10 : y.val ≤ 10
          · refine Or.inr (Or.inl ⟨⟨y.val - 6, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩)
            convert hgy using 2; ext; dsimp; omega
          · refine Or.inr (Or.inr ⟨⟨y.val - 11, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩)
            convert hgy using 2; ext; dsimp; omega
    · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨by decide, by rw [hg2.1]; exact hg2_0 0⟩
      · exact ⟨by intro e; have := congrArg Fin.val e; dsimp at this; omega, hi⟩
      · exact ⟨by intro e; have := congrArg Fin.val e; dsimp at this; omega, hi⟩
  have hcards : 1 + S1.card + S2.card = 5 := by
    rw [hpart1] at hdeg1_0
    rw [card_insert_of_notMem (by
          simp only [mem_union, mem_image, not_or]
          exact ⟨by rintro ⟨i, _, h⟩; have := congrArg Fin.val h; dsimp at this; omega,
                 by rintro ⟨i, _, h⟩; have := congrArg Fin.val h; dsimp at this; omega⟩),
        card_union_of_disjoint (disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
          obtain ⟨j, _, h⟩ := mem_image.mp hx2
          have := congrArg Fin.val h; dsimp at this; omega),
        card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      at hdeg1_0
    omega
  obtain ⟨δ1, hδ1_cyc, hδ1_mem⟩ := dihedral5_two S1 (by omega) hS1_ind
  obtain ⟨δ2, hδ2_cyc, hδ2_mem⟩ := dihedral5_two S2 (by omega) hS2_ind
  let σ2 : Equiv.Perm (Fin 16) :=
    (liftPermBlock 6 (by decide) δ1).trans (liftPermBlock 11 (by decide) δ2)
  have hσ2_low : ∀ x : Fin 16, x.val ≤ 5 → σ2 x = x := fun x hx => by
    dsimp [σ2]
    rw [liftPermBlock_outside 6 _ _ _ (by omega), liftPermBlock_outside 11 _ _ _ (by omega)]
  have hσ2_b1 : ∀ i : Fin 5, σ2 ⟨6 + i.val, by omega⟩ = ⟨6 + (δ1 i).val, by have := (δ1 i).isLt; omega⟩ := by
    intro i; dsimp [σ2]
    rw [liftPermBlock_inside 6 _ δ1 i,
        liftPermBlock_outside 11 _ _ _ (by have := (δ1 i).isLt; dsimp; omega)]
  have hσ2_b2 : ∀ i : Fin 5, σ2 ⟨11 + i.val, by omega⟩ = ⟨11 + (δ2 i).val, by have := (δ2 i).isLt; omega⟩ := by
    intro i; dsimp [σ2]
    rw [liftPermBlock_outside 6 _ _ _ (by dsimp; omega),
        liftPermBlock_inside 11 _ δ2 i]
  refine ⟨σ2.trans (σ1.trans σ0), ?_⟩
  intro x y hxy
  dsimp only [SatisfiesDom]
  rw [initDom16_hasBit_eq x y hxy]
  have hchain : g ((σ2.trans (σ1.trans σ0)) x) ((σ2.trans (σ1.trans σ0)) y) = g2 (σ2 x) (σ2 y) := by
    dsimp [Equiv.trans_apply]
    rw [← hg1_def, ← hg2_def]
  rw [hchain]
  -- Verify each branch of `normal16Allow`!
  have hdist_add : ∀ (off : ℕ) (i j : Fin 5),
      (Nat.dist (off + i.val) (off + j.val) == 1 || Nat.dist (off + i.val) (off + j.val) == 4) =
        isCycleDist5 i j := by
    intro off i j; simp [isCycleDist5, Nat.dist_add_add_left]
  unfold normal16Allow
  by_cases hc1 : ((x.val == 0 && (1 ≤ y.val && y.val ≤ 5)) ||
      (y.val == 0 && (1 ≤ x.val && x.val ≤ 5))) = true
  · rw [ite_bool_true hc1]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
    rcases hc1 with ⟨hx0, hy1, hy5⟩ | ⟨hy0, hx1, hx5⟩
    · have ex : x = 0 := Fin.ext hx0
      have ey : y = ⟨1 + (y.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ex, ey, hσ2_low 0 (by decide), hσ2_low _ (by dsimp; omega),
          hg2_0 ⟨y.val - 1, by omega⟩]
      rfl
    · have ey : y = 0 := Fin.ext hy0
      have ex : x = ⟨1 + (x.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hg2.1, ey, ex, hσ2_low 0 (by decide), hσ2_low _ (by dsimp; omega),
          hg2_0 ⟨x.val - 1, by omega⟩]
      rfl
  · rw [ite_bool_false hc1]
    by_cases hc2 : ((x.val == 0 && (6 ≤ y.val && y.val ≤ 10)) ||
        (y.val == 0 && (6 ≤ x.val && x.val ≤ 10))) = true
    · rw [ite_bool_true hc2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      rcases hc2 with ⟨hx0, hy6, hy10⟩ | ⟨hy0, hx6, hx10⟩
      · have ex : x = 0 := Fin.ext hx0
        have ey : y = ⟨6 + (y.val - 6), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ex, ey, hσ2_low 0 (by decide), hσ2_b1 ⟨y.val - 6, by omega⟩, hg2_1]
        rfl
      · have ey : y = 0 := Fin.ext hy0
        have ex : x = ⟨6 + (x.val - 6), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hg2.1, ey, ex, hσ2_low 0 (by decide), hσ2_b1 ⟨x.val - 6, by omega⟩, hg2_1]
        rfl
    · rw [ite_bool_false hc2]
      by_cases hc3 : ((x.val == 0 && (11 ≤ y.val && y.val ≤ 15)) ||
          (y.val == 0 && (11 ≤ x.val && x.val ≤ 15))) = true
      · rw [ite_bool_true hc3]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc3
        rcases hc3 with ⟨hx0, hy11, hy15⟩ | ⟨hy0, hx11, hx15⟩
        · have ex : x = 0 := Fin.ext hx0
          have ey : y = ⟨11 + (y.val - 11), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [ex, ey, hσ2_low 0 (by decide), hσ2_b2 ⟨y.val - 11, by omega⟩, hg2_2]
          rfl
        · have ey : y = 0 := Fin.ext hy0
          have ex : x = ⟨11 + (x.val - 11), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hg2.1, ey, ex, hσ2_low 0 (by decide), hσ2_b2 ⟨x.val - 11, by omega⟩, hg2_2]
          rfl
      · rw [ite_bool_false hc3]
        by_cases hc4 : (1 ≤ x.val && x.val ≤ 5 && (1 ≤ y.val && y.val ≤ 5)) = true
        · rw [ite_bool_true hc4]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc4
          rcases hc4 with ⟨⟨hx1, hx5⟩, hy1, hy5⟩
          let ix : Fin 5 := ⟨x.val - 1, by omega⟩
          let iy : Fin 5 := ⟨y.val - 1, by omega⟩
          have ex : x = ⟨1 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
          have ey : y = ⟨1 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
          have hxv : x.val = 1 + ix.val := by dsimp [ix]; omega
          have hyv : y.val = 1 + iy.val := by dsimp [iy]; omega
          have hne_i : ix ≠ iy := fun e => hxy (ex.trans ((congrArg (fun t : Fin 5 => (⟨1 + t.val, by omega⟩ : Fin 16)) e).trans ey.symm))
          have hgeq : g2 (σ2 x) (σ2 y) = if isCycleDist5 ix iy then 1 else 2 := by
            have hsx : σ2 x = ⟨1 + ix.val, by omega⟩ :=
              (congrArg σ2 ex).trans (hσ2_low _ (by dsimp [ix]; omega))
            have hsy : σ2 y = ⟨1 + iy.val, by omega⟩ :=
              (congrArg σ2 ey).trans (hσ2_low _ (by dsimp [iy]; omega))
            rw [congrArg₂ g2 hsx hsy]
            exact hg2_c0 ix iy hne_i
          rw [hgeq, hxv, hyv, hdist_add 1 ix iy]
          cases isCycleDist5 ix iy <;> rfl
        · rw [ite_bool_false hc4]
          by_cases hc5 : (6 ≤ x.val && x.val ≤ 10 && (6 ≤ y.val && y.val ≤ 10)) = true
          · rw [ite_bool_true hc5]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
            rcases hc5 with ⟨⟨hx6, hx10⟩, hy6, hy10⟩
            let ix : Fin 5 := ⟨x.val - 6, by omega⟩
            let iy : Fin 5 := ⟨y.val - 6, by omega⟩
            have ex : x = ⟨6 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
            have ey : y = ⟨6 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
            have hxv : x.val = 6 + ix.val := by dsimp [ix]; omega
            have hyv : y.val = 6 + iy.val := by dsimp [iy]; omega
            have hne_i : ix ≠ iy := fun e => hxy (ex.trans ((congrArg (fun t : Fin 5 => (⟨6 + t.val, by omega⟩ : Fin 16)) e).trans ey.symm))
            have hgeq : g2 (σ2 x) (σ2 y) = if isCycleDist5 ix iy then 0 else 2 := by
              have hsx : σ2 x = ⟨6 + (δ1 ix).val, by have := (δ1 ix).isLt; omega⟩ :=
                (congrArg σ2 ex).trans (hσ2_b1 ix)
              have hsy : σ2 y = ⟨6 + (δ1 iy).val, by have := (δ1 iy).isLt; omega⟩ :=
                (congrArg σ2 ey).trans (hσ2_b1 iy)
              rw [congrArg₂ g2 hsx hsy,
                  hg2_c1 (δ1 ix) (δ1 iy) (δ1.injective.ne hne_i), hδ1_cyc ix iy hne_i]
            rw [hgeq, hxv, hyv, hdist_add 6 ix iy]
            cases isCycleDist5 ix iy <;> rfl
          · rw [ite_bool_false hc5]
            by_cases hc6 : (11 ≤ x.val && x.val ≤ 15 && (11 ≤ y.val && y.val ≤ 15)) = true
            · rw [ite_bool_true hc6]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc6
              rcases hc6 with ⟨⟨hx11, hx15⟩, hy11, hy15⟩
              let ix : Fin 5 := ⟨x.val - 11, by omega⟩
              let iy : Fin 5 := ⟨y.val - 11, by omega⟩
              have ex : x = ⟨11 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
              have ey : y = ⟨11 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
              have hxv : x.val = 11 + ix.val := by dsimp [ix]; omega
              have hyv : y.val = 11 + iy.val := by dsimp [iy]; omega
              have hne_i : ix ≠ iy := fun e => hxy (ex.trans ((congrArg (fun t : Fin 5 => (⟨11 + t.val, by omega⟩ : Fin 16)) e).trans ey.symm))
              have hgeq : g2 (σ2 x) (σ2 y) = if isCycleDist5 ix iy then 0 else 1 := by
                have hsx : σ2 x = ⟨11 + (δ2 ix).val, by have := (δ2 ix).isLt; omega⟩ :=
                  (congrArg σ2 ex).trans (hσ2_b2 ix)
                have hsy : σ2 y = ⟨11 + (δ2 iy).val, by have := (δ2 iy).isLt; omega⟩ :=
                  (congrArg σ2 ey).trans (hσ2_b2 iy)
                rw [congrArg₂ g2 hsx hsy,
                    hg2_c2 (δ2 ix) (δ2 iy) (δ2.injective.ne hne_i), hδ2_cyc ix iy hne_i]
              rw [hgeq, hxv, hyv, hdist_add 11 ix iy]
              cases isCycleDist5 ix iy <;> rfl
            · rw [ite_bool_false hc6]
              by_cases hc7 : ((x.val == 1 && (6 ≤ y.val && y.val ≤ 10)) ||
                  (y.val == 1 && (6 ≤ x.val && x.val ≤ 10))) = true
              · rw [ite_bool_true hc7]
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc7
                rcases hc7 with ⟨hx1, hy6, hy10⟩ | ⟨hy1, hx6, hx10⟩
                · simp only [hx1, beq_self_eq_true, ↓reduceIte]
                  let iy : Fin 5 := ⟨y.val - 6, by omega⟩
                  have ex : x = 1 := Fin.ext hx1
                  have ey : y = ⟨6 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
                  have hgeq : g2 (σ2 x) (σ2 y) = g2 1 ⟨6 + (δ1 iy).val, by have := (δ1 iy).isLt; omega⟩ :=
                    congrArg₂ g2 ((congrArg σ2 ex).trans (hσ2_low 1 (by decide)))
                      ((congrArg σ2 ey).trans (hσ2_b1 iy))
                  rw [hgeq]
                  have hm := hδ1_mem iy
                  simp only [S1, mem_filter, mem_univ, true_and] at hm
                  by_cases hv : (y.val == 6 || y.val == 8) = true
                  · rw [ite_bool_true hv]
                    have hiy : iy = 0 ∨ iy = 2 := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hv
                      rcases hv with h | h <;> [left; right] <;> ext <;> dsimp [iy] <;> omega
                    rw [hm.mpr hiy]; rfl
                  · rw [ite_bool_false hv]
                    have hniy : ¬ (iy = 0 ∨ iy = 2) := by
                      rintro (h | h) <;>
                        { have := congrArg Fin.val h; dsimp [iy] at this; simp at hv; omega }
                    exact fin3_bne_zero_of_ne _ (fun e => hniy (hm.mp e))
                · have hne1x : ¬ (x.val == 1) = true := by simp; omega
                  simp only [hne1x, Bool.false_eq_true, ↓reduceIte]
                  let ix : Fin 5 := ⟨x.val - 6, by omega⟩
                  have ey : y = 1 := Fin.ext hy1
                  have ex : x = ⟨6 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
                  have hgeq : g2 (σ2 x) (σ2 y) = g2 1 ⟨6 + (δ1 ix).val, by have := (δ1 ix).isLt; omega⟩ := by
                    rw [hg2.1]
                    exact congrArg₂ g2 ((congrArg σ2 ey).trans (hσ2_low 1 (by decide)))
                      ((congrArg σ2 ex).trans (hσ2_b1 ix))
                  rw [hgeq]
                  have hm := hδ1_mem ix
                  simp only [S1, mem_filter, mem_univ, true_and] at hm
                  by_cases hv : (x.val == 6 || x.val == 8) = true
                  · rw [ite_bool_true hv]
                    have hix : ix = 0 ∨ ix = 2 := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hv
                      rcases hv with h | h <;> [left; right] <;> ext <;> dsimp [ix] <;> omega
                    rw [hm.mpr hix]; rfl
                  · rw [ite_bool_false hv]
                    have hnix : ¬ (ix = 0 ∨ ix = 2) := by
                      rintro (h | h) <;>
                        { have := congrArg Fin.val h; dsimp [ix] at this; simp at hv; omega }
                    exact fin3_bne_zero_of_ne _ (fun e => hnix (hm.mp e))
              · rw [ite_bool_false hc7]
                by_cases hc8 : ((x.val == 1 && (11 ≤ y.val && y.val ≤ 15)) ||
                    (y.val == 1 && (11 ≤ x.val && x.val ≤ 15))) = true
                · rw [ite_bool_true hc8]
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc8
                  rcases hc8 with ⟨hx1, hy11, hy15⟩ | ⟨hy1, hx11, hx15⟩
                  · simp only [hx1, beq_self_eq_true, ↓reduceIte]
                    let iy : Fin 5 := ⟨y.val - 11, by omega⟩
                    have ex : x = 1 := Fin.ext hx1
                    have ey : y = ⟨11 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
                    have hgeq : g2 (σ2 x) (σ2 y) = g2 1 ⟨11 + (δ2 iy).val, by have := (δ2 iy).isLt; omega⟩ :=
                      congrArg₂ g2 ((congrArg σ2 ex).trans (hσ2_low 1 (by decide)))
                        ((congrArg σ2 ey).trans (hσ2_b2 iy))
                    rw [hgeq]
                    have hm := hδ2_mem iy
                    simp only [S2, mem_filter, mem_univ, true_and] at hm
                    by_cases hv : (y.val == 11 || y.val == 13) = true
                    · rw [ite_bool_true hv]
                      have hiy : iy = 0 ∨ iy = 2 := by
                        simp only [Bool.or_eq_true, beq_iff_eq] at hv
                        rcases hv with h | h <;> [left; right] <;> ext <;> dsimp [iy] <;> omega
                      rw [hm.mpr hiy]; rfl
                    · rw [ite_bool_false hv]
                      have hniy : ¬ (iy = 0 ∨ iy = 2) := by
                        rintro (h | h) <;>
                          { have := congrArg Fin.val h; dsimp [iy] at this; simp at hv; omega }
                      exact fin3_bne_zero_of_ne _ (fun e => hniy (hm.mp e))
                  · have hne1x : ¬ (x.val == 1) = true := by simp; omega
                    simp only [hne1x, Bool.false_eq_true, ↓reduceIte]
                    let ix : Fin 5 := ⟨x.val - 11, by omega⟩
                    have ey : y = 1 := Fin.ext hy1
                    have ex : x = ⟨11 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
                    have hgeq : g2 (σ2 x) (σ2 y) = g2 1 ⟨11 + (δ2 ix).val, by have := (δ2 ix).isLt; omega⟩ := by
                      rw [hg2.1]
                      exact congrArg₂ g2 ((congrArg σ2 ey).trans (hσ2_low 1 (by decide)))
                        ((congrArg σ2 ex).trans (hσ2_b2 ix))
                    rw [hgeq]
                    have hm := hδ2_mem ix
                    simp only [S2, mem_filter, mem_univ, true_and] at hm
                    by_cases hv : (x.val == 11 || x.val == 13) = true
                    · rw [ite_bool_true hv]
                      have hix : ix = 0 ∨ ix = 2 := by
                        simp only [Bool.or_eq_true, beq_iff_eq] at hv
                        rcases hv with h | h <;> [left; right] <;> ext <;> dsimp [ix] <;> omega
                      rw [hm.mpr hix]; rfl
                    · rw [ite_bool_false hv]
                      have hnix : ¬ (ix = 0 ∨ ix = 2) := by
                        rintro (h | h) <;>
                          { have := congrArg Fin.val h; dsimp [ix] at this; simp at hv; omega }
                      exact fin3_bne_zero_of_ne _ (fun e => hnix (hm.mp e))
                · rw [ite_bool_false hc8]

/-- **Classification of triangle-free 3-colourings of `K_16`** (Kalbfleisch–Stanton 1968):
every symmetric triangle-free 3-colouring `g` of `Fin 16` is fixed-colour vertex-isomorphic to
either Kalbfleisch–Stanton's twisted `clebschT16` or Greenwood–Gleason's untwisted `clebschU16`. -/
theorem clebsch16_classification {g : Fin 16 → Fin 16 → Fin 3}
    (hg : SymTriangleFree3 16 g) :
    ∃ σ : Equiv.Perm (Fin 16),
      (∀ x y : Fin 16, x ≠ y → g x y = clebschT16 (σ x) (σ y)) ∨
      (∀ x y : Fin 16, x ≠ y → g x y = clebschU16 (σ x) (σ y)) := by
  obtain ⟨σ0, hsat⟩ := exists_perm_satisfies_initDom16 hg
  obtain ⟨t, hchk⟩ := check_clebsch16_normal
  obtain ⟨σ1, hT | hU⟩ := checkKTree_sound le_rfl (hg.comp_perm σ0) t initDom16 hchk hsat
  · refine ⟨σ0.symm.trans σ1, Or.inl fun x y hxy => ?_⟩
    simpa using hT (σ0.symm x) (σ0.symm y) (σ0.symm.injective.ne hxy)
  · refine ⟨σ0.symm.trans σ1, Or.inr fun x y hxy => ?_⟩
    simpa using hU (σ0.symm x) (σ0.symm y) (σ0.symm.injective.ne hxy)

/-! ### Normal-form equivalence for `initDom15`, unique extension, and embedding of `K_15` -/

private def swapBlocks15Fun (x : Fin 15) : Fin 15 :=
  if _ : x.val < 5 then x
  else if _ : x.val < 10 then ⟨x.val + 5, by omega⟩
  else ⟨x.val - 5, by omega⟩

private theorem swapBlocks15Fun_invol (x : Fin 15) :
    swapBlocks15Fun (swapBlocks15Fun x) = x := by
  revert x; decide +kernel

private def swapBlocks15 : Equiv.Perm (Fin 15) where
  toFun := swapBlocks15Fun
  invFun := swapBlocks15Fun
  left_inv := swapBlocks15Fun_invol
  right_inv := swapBlocks15Fun_invol

private theorem swapBlocks15_low : ∀ x : Fin 15, x.val ≤ 4 → swapBlocks15 x = x := by
  decide

private theorem swapBlocks15_b1 :
    ∀ i : Fin 5, swapBlocks15 ⟨5 + i.val, by omega⟩ = ⟨10 + i.val, by omega⟩ := by
  decide

private theorem swapBlocks15_b2 :
    ∀ i : Fin 5, swapBlocks15 ⟨10 + i.val, by omega⟩ = ⟨5 + i.val, by omega⟩ := by
  decide

private def normal15Allow (x y : Fin 15) (q : Fin 3) : Bool :=
  if (x.val == 0 && (1 ≤ y.val && y.val ≤ 4)) || (y.val == 0 && (1 ≤ x.val && x.val ≤ 4)) then
    q.val == 0
  else if (x.val == 0 && (5 ≤ y.val && y.val ≤ 9)) || (y.val == 0 && (5 ≤ x.val && x.val ≤ 9)) then
    q.val == 1
  else if (x.val == 0 && (10 ≤ y.val && y.val ≤ 14)) || (y.val == 0 && (10 ≤ x.val && x.val ≤ 14)) then
    q.val == 2
  else if 1 ≤ x.val && x.val ≤ 4 && (1 ≤ y.val && y.val ≤ 4) then
    if (x.val == 2 && y.val == 3) || (x.val == 3 && y.val == 2) then q.val == 1
    else if (x.val == 2 && y.val == 4) || (x.val == 4 && y.val == 2) then q.val == 2
    else q.val != 0
  else if 5 ≤ x.val && x.val ≤ 9 && (5 ≤ y.val && y.val ≤ 9) then
    q.val == (if Nat.dist x.val y.val == 1 || Nat.dist x.val y.val == 4 then 0 else 2)
  else if 10 ≤ x.val && x.val ≤ 14 && (10 ≤ y.val && y.val ≤ 14) then
    q.val == (if Nat.dist x.val y.val == 1 || Nat.dist x.val y.val == 4 then 0 else 1)
  else if (x.val == 1 && (5 ≤ y.val && y.val ≤ 14)) || (y.val == 1 && (5 ≤ x.val && x.val ≤ 14)) then
    let v := if x.val == 1 then y.val else x.val
    if v == 5 || v == 7 || v == 10 then q.val == 0 else q.val != 0
  else true

private theorem initDom15_hasBit_eq :
    ∀ x y : Fin 15, x ≠ y → ∀ q : Fin 3,
      initDom15.hasBit x.val y.val q.val = normal15Allow x y q := by
  decide +kernel

private theorem step01_perm15 {g : Fin 15 → Fin 15 → Fin 3}
    (hg : SymTriangleFree3 15 g) {u v : Fin 15} (huv : u ≠ v) (q : Fin 3)
    (hcol : g u v = q)
    (hdu : ((univ : Finset (Fin 15)).filter fun y => y ≠ u ∧ g u y = q).card = 4)
    (hdv : ((univ : Finset (Fin 15)).filter fun y => y ≠ v ∧ g v y = q).card = 4) :
    ∃ g1 : Fin 15 → Fin 15 → Fin 3,
      SymTriangleFree3 15 g1 ∧
      (∀ x : Fin 15, 1 ≤ x.val → x.val ≤ 4 → g1 0 x = 0) ∧
      (∀ i : Fin 5, g1 0 ⟨5 + i.val, by omega⟩ = 1) ∧
      (∀ i : Fin 5, g1 0 ⟨10 + i.val, by omega⟩ = 2) ∧
      ((univ : Finset (Fin 15)).filter fun y => y ≠ 1 ∧ g1 1 y = 0).card = 4 := by
  let π0 : Equiv.Perm (Fin 3) := Equiv.swap q 0
  let v' : Fin 15 := Equiv.swap (0 : Fin 15) u v
  have hv'0 : v' ≠ 0 := fun e => huv ((Equiv.swap (0 : Fin 15) u).injective
    (e.trans (Equiv.swap_apply_right (0 : Fin 15) u).symm)).symm
  let τ_uv : Equiv.Perm (Fin 15) := (Equiv.swap 1 v').trans (Equiv.swap 0 u)
  have hτ_0 : τ_uv 0 = u := by
    dsimp [τ_uv]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) hv'0.symm, Equiv.swap_apply_left]
  have hτ_1 : τ_uv 1 = v := by
    dsimp [τ_uv, v']
    rw [Equiv.swap_apply_left, Equiv.swap_apply_self]
  let g0 : Fin 15 → Fin 15 → Fin 3 := fun x y => π0 (g (τ_uv x) (τ_uv y))
  have hg0 : SymTriangleFree3 15 g0 := (hg.comp_perm τ_uv).comp_colorPerm π0
  have hg0_01 : g0 0 1 = 0 := by
    dsimp [g0, π0]; rw [hτ_0, hτ_1, hcol, Equiv.swap_apply_left]
  have hdeg0_0 : ((univ : Finset (Fin 15)).filter fun y => y ≠ 0 ∧ g0 0 y = 0).card = 4 := by
    rw [← hdu]
    refine card_bij (fun y _ => τ_uv y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hne, hgy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_univ _, fun e => hne (τ_uv.injective (e.trans hτ_0.symm)), ?_⟩
      have : π0 (g (τ_uv 0) (τ_uv y)) = π0 q := by
        dsimp [g0] at hgy; rw [hgy]; exact (Equiv.swap_apply_left q 0).symm
      rw [← hτ_0]; exact π0.injective this
    · intro y1 _ y2 _ e; exact τ_uv.injective e
    · intro z hz
      obtain ⟨_, hne, hgz⟩ := mem_filter.mp hz
      refine ⟨τ_uv.symm z, mem_filter.mpr ⟨mem_univ _,
        fun e => hne (by rw [← τ_uv.apply_symm_apply z, e, hτ_0]), ?_⟩, τ_uv.apply_symm_apply z⟩
      dsimp [g0, π0]; rw [hτ_0, τ_uv.apply_symm_apply, hgz, Equiv.swap_apply_left]
  have hdeg1_0 : ((univ : Finset (Fin 15)).filter fun y => y ≠ 1 ∧ g0 1 y = 0).card = 4 := by
    rw [← hdv]
    refine card_bij (fun y _ => τ_uv y) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hne, hgy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_univ _, fun e => hne (τ_uv.injective (e.trans hτ_1.symm)), ?_⟩
      have : π0 (g (τ_uv 1) (τ_uv y)) = π0 q := by
        dsimp [g0] at hgy; rw [hgy]; exact (Equiv.swap_apply_left q 0).symm
      rw [← hτ_1]; exact π0.injective this
    · intro y1 _ y2 _ e; exact τ_uv.injective e
    · intro z hz
      obtain ⟨_, hne, hgz⟩ := mem_filter.mp hz
      refine ⟨τ_uv.symm z, mem_filter.mpr ⟨mem_univ _,
        fun e => hne (by rw [← τ_uv.apply_symm_apply z, e, hτ_1]), ?_⟩, τ_uv.apply_symm_apply z⟩
      dsimp [g0, π0]; rw [hτ_1, τ_uv.apply_symm_apply, hgz, Equiv.swap_apply_left]
  let N0 : Finset (Fin 15) := (univ : Finset (Fin 15)).filter fun y => y ≠ 0 ∧ g0 0 y = 0
  let N0' : Finset (Fin 15) := N0.erase 1
  let N1 : Finset (Fin 15) := (univ : Finset (Fin 15)).filter fun y => y ≠ 0 ∧ g0 0 y = 1
  let N2 : Finset (Fin 15) := (univ : Finset (Fin 15)).filter fun y => y ≠ 0 ∧ g0 0 y = 2
  have h1_in : (1 : Fin 15) ∈ N0 := mem_filter.mpr ⟨mem_univ _, by decide, hg0_01⟩
  have hN0_card : N0.card = 4 := hdeg0_0
  have hN0' : N0'.card = 3 := by rw [card_erase_of_mem h1_in, hN0_card]
  have l1 : N1.card ≤ 5 := deg3_le_five hg0 0 1
  have l2 : N2.card ≤ 5 := deg3_le_five hg0 0 2
  have sm : N0.card + N1.card + N2.card = 15 - 1 := sum_deg3_eq g0 0
  have hN1 : N1.card = 5 := by omega
  have hN2 : N2.card = 5 := by omega
  let e0 := N0'.orderEmbOfFin hN0'
  let e1 := N1.orderEmbOfFin hN1
  let e2 := N2.orderEmbOfFin hN2
  let f0 : Fin 15 → Fin 15 := fun x =>
    if hx0 : x.val = 0 then 0
    else if hx1 : x.val = 1 then 1
    else if hx4 : x.val ≤ 4 then e0 ⟨x.val - 2, by omega⟩
    else if hx9 : x.val ≤ 9 then e1 ⟨x.val - 5, by omega⟩
    else e2 ⟨x.val - 10, by omega⟩
  have hf0_surj : Function.Surjective f0 := by
    intro y
    by_cases hy0 : y = 0
    · refine ⟨0, ?_⟩; rw [hy0]; dsimp only [f0]; exact dite_true' rfl
    · by_cases hy1 : y = 1
      · refine ⟨1, ?_⟩; rw [hy1]; dsimp only [f0]
        rw [dite_false' (by decide)]; exact dite_true' (by decide)
      · generalize hgy : g0 0 y = c
        fin_cases c
        · have hyN : y ∈ Set.range e0 := by
            rw [Finset.range_orderEmbOfFin]
            exact mem_coe.mpr (mem_erase.mpr ⟨hy1, mem_filter.mpr ⟨mem_univ _, hy0, hgy⟩⟩)
          obtain ⟨i, rfl⟩ := hyN
          refine ⟨⟨2 + i.val, by omega⟩, ?_⟩
          dsimp only [f0]
          rw [dite_false' (by omega), dite_false' (by omega), dite_true' (by omega)]
          congr 1; ext; dsimp; omega
        · have hyN : y ∈ Set.range e1 := by
            rw [Finset.range_orderEmbOfFin]
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy0, hgy⟩)
          obtain ⟨i, rfl⟩ := hyN
          refine ⟨⟨5 + i.val, by omega⟩, ?_⟩
          dsimp only [f0]
          rw [dite_false' (by omega), dite_false' (by omega),
              dite_false' (by omega), dite_true' (by omega)]
          congr 1; ext; dsimp; omega
        · have hyN : y ∈ Set.range e2 := by
            rw [Finset.range_orderEmbOfFin]
            exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hy0, hgy⟩)
          obtain ⟨i, rfl⟩ := hyN
          refine ⟨⟨10 + i.val, by omega⟩, ?_⟩
          dsimp only [f0]
          rw [dite_false' (by omega), dite_false' (by omega),
              dite_false' (by omega), dite_false' (by omega)]
          congr 1; ext; dsimp; omega
  let σ0 : Equiv.Perm (Fin 15) :=
    Equiv.ofBijective f0 ((Fintype.bijective_iff_surjective_and_card f0).mpr ⟨hf0_surj, rfl⟩)
  have hσ0_0 : σ0 0 = 0 := by
    change f0 0 = 0; dsimp only [f0]; exact dite_true' rfl
  have hσ0_1 : σ0 1 = 1 := by
    change f0 1 = 1; dsimp only [f0]; rw [dite_false' (by decide)]; exact dite_true' (by decide)
  let g1 : Fin 15 → Fin 15 → Fin 3 := fun x y => g0 (σ0 x) (σ0 y)
  refine ⟨g1, hg0.comp_perm σ0, ?_, ?_, ?_, ?_⟩
  · intro x hx1 hx4
    by_cases hx_one : x.val = 1
    · have ex : x = 1 := Fin.ext hx_one
      rw [ex]; dsimp [g1]; rw [hσ0_0, hσ0_1, hg0_01]
    · have hmem : e0 ⟨x.val - 2, by omega⟩ ∈ N0' := orderEmbOfFin_mem N0' hN0' _
      have hx_eq : σ0 x = e0 ⟨x.val - 2, by omega⟩ := by
        change f0 x = _; dsimp only [f0]
        rw [dite_false' (by omega), dite_false' hx_one, dite_true' hx4]
      dsimp [g1]; rw [hσ0_0, hx_eq]
      exact (mem_filter.mp (mem_of_mem_erase hmem)).2.2
  · intro i
    have hmem : e1 i ∈ N1 := orderEmbOfFin_mem N1 hN1 i
    have hi : σ0 ⟨5 + i.val, by omega⟩ = e1 i := by
      change f0 ⟨5 + i.val, by omega⟩ = e1 i
      dsimp only [f0]
      rw [dite_false' (by omega), dite_false' (by omega),
          dite_false' (by omega), dite_true' (by omega)]
      congr 1; ext; dsimp; omega
    dsimp [g1]; rw [hσ0_0, hi]; exact (mem_filter.mp hmem).2.2
  · intro i
    have hmem : e2 i ∈ N2 := orderEmbOfFin_mem N2 hN2 i
    have hi : σ0 ⟨10 + i.val, by omega⟩ = e2 i := by
      change f0 ⟨10 + i.val, by omega⟩ = e2 i
      dsimp only [f0]
      rw [dite_false' (by omega), dite_false' (by omega),
          dite_false' (by omega), dite_false' (by omega)]
      congr 1; ext; dsimp; omega
    dsimp [g1]; rw [hσ0_0, hi]; exact (mem_filter.mp hmem).2.2
  · rw [← hdeg1_0]
    refine card_bij (fun y _ => σ0 y) ?_ ?_ ?_
    · intro y hy; obtain ⟨_, hne, hgy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _, fun e => hne (σ0.injective (e.trans hσ0_1.symm)),
        by rw [← hσ0_1]; exact hgy⟩
    · intro y1 _ y2 _ e; exact σ0.injective e
    · intro z hz; obtain ⟨_, hne, hgz⟩ := mem_filter.mp hz
      exact ⟨σ0.symm z, mem_filter.mpr ⟨mem_univ _,
        fun e => hne (by rw [← σ0.apply_symm_apply z, e, hσ0_1]),
        by dsimp [g1]; rw [hσ0_1, σ0.apply_symm_apply]; exact hgz⟩, σ0.apply_symm_apply z⟩

private theorem step2_perm15 {g1 : Fin 15 → Fin 15 → Fin 3} (hg1 : SymTriangleFree3 15 g1)
    (hg1_0 : ∀ x : Fin 15, 1 ≤ x.val → x.val ≤ 4 → g1 0 x = 0)
    (hg1_1 : ∀ i : Fin 5, g1 0 ⟨5 + i.val, by omega⟩ = 1)
    (hg1_2 : ∀ i : Fin 5, g1 0 ⟨10 + i.val, by omega⟩ = 2)
    (hdeg1_g1 : ((univ : Finset (Fin 15)).filter fun y => y ≠ 1 ∧ g1 1 y = 0).card = 4) :
    ∃ g2 : Fin 15 → Fin 15 → Fin 3,
      SymTriangleFree3 15 g2 ∧
      (∀ x : Fin 15, 1 ≤ x.val → x.val ≤ 4 → g2 0 x = 0) ∧
      (∀ i : Fin 5, g2 0 ⟨5 + i.val, by omega⟩ = 1) ∧
      (∀ i : Fin 5, g2 0 ⟨10 + i.val, by omega⟩ = 2) ∧
      (∀ i j : Fin 5, i ≠ j → g2 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ =
        if isCycleDist5 i j then 0 else 2) ∧
      (∀ i j : Fin 5, i ≠ j → g2 ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ =
        if isCycleDist5 i j then 0 else 1) ∧
      (∀ x y : Fin 15, 1 ≤ x.val → x.val ≤ 4 → 1 ≤ y.val → y.val ≤ 4 → x ≠ y → g2 x y ≠ 0) ∧
      ((univ : Finset (Fin 15)).filter fun y => y ≠ 1 ∧ g2 1 y = 0).card = 4 := by
  have hne1_b1 : ∀ i j : Fin 5, i ≠ j → g1 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ ≠ 1 := by
    intro i j hij hc
    exact hg1.2 0 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      ⟨(hg1_1 i).trans hc.symm, (hg1_1 i).trans (hg1_1 j).symm⟩
  have hne2_b2 : ∀ i j : Fin 5, i ≠ j → g1 ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ ≠ 2 := by
    intro i j hij hc
    exact hg1.2 0 ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
      (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
      ⟨(hg1_2 i).trans hc.symm, (hg1_2 i).trans (hg1_2 j).symm⟩
  obtain ⟨τ1, hτ1⟩ := pentagon_perm
    (h := fun i j => g1 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ == 0)
    (fun i j => by rw [hg1.1])
    (fun a b c hab hbc hac ⟨e12, e13⟩ =>
      hg1.2 _ _ _
        (fun e => hab (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hbc (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hac (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        ⟨fin3_eq_of_ne_beq _ _ 1 0 (by decide) (hne1_b1 a b hab) (hne1_b1 b c hbc) e12,
         fin3_eq_of_ne_beq _ _ 1 0 (by decide) (hne1_b1 a b hab) (hne1_b1 a c hac) e13⟩)
  obtain ⟨τ2, hτ2⟩ := pentagon_perm
    (h := fun i j => g1 ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ == 0)
    (fun i j => by rw [hg1.1])
    (fun a b c hab hbc hac ⟨e12, e13⟩ =>
      hg1.2 _ _ _
        (fun e => hab (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hbc (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (fun e => hac (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        ⟨fin3_eq_of_ne_beq _ _ 2 0 (by decide) (hne2_b2 a b hab) (hne2_b2 b c hbc) e12,
         fin3_eq_of_ne_beq _ _ 2 0 (by decide) (hne2_b2 a b hab) (hne2_b2 a c hac) e13⟩)
  let σ1 : Equiv.Perm (Fin 15) :=
    (liftPermBlock 5 (by decide) τ1).trans (liftPermBlock 10 (by decide) τ2)
  have hσ1_low : ∀ x : Fin 15, x.val ≤ 4 → σ1 x = x := fun x hx => by
    dsimp [σ1]
    rw [liftPermBlock_outside 5 _ _ _ (by omega), liftPermBlock_outside 10 _ _ _ (by omega)]
  have hσ1_b1 : ∀ i : Fin 5, σ1 ⟨5 + i.val, by omega⟩ = ⟨5 + (τ1 i).val, by have := (τ1 i).isLt; omega⟩ := by
    intro i; dsimp [σ1]
    rw [liftPermBlock_inside 5 _ τ1 i,
        liftPermBlock_outside 10 _ _ _ (by have := (τ1 i).isLt; dsimp; omega)]
  have hσ1_b2 : ∀ i : Fin 5, σ1 ⟨10 + i.val, by omega⟩ = ⟨10 + (τ2 i).val, by have := (τ2 i).isLt; omega⟩ := by
    intro i; dsimp [σ1]
    rw [liftPermBlock_outside 5 _ _ _ (by dsimp; omega),
        liftPermBlock_inside 10 _ τ2 i]
  let g2 : Fin 15 → Fin 15 → Fin 3 := fun x y => g1 (σ1 x) (σ1 y)
  have hg2 : SymTriangleFree3 15 g2 := hg1.comp_perm σ1
  have hg2_0 : ∀ x : Fin 15, 1 ≤ x.val → x.val ≤ 4 → g2 0 x = 0 := fun x h1 h4 => by
    dsimp [g2]; rw [hσ1_low 0 (by decide), hσ1_low x h4]; exact hg1_0 x h1 h4
  refine ⟨g2, hg2, hg2_0,
    fun i => by dsimp [g2]; rw [hσ1_low 0 (by decide), hσ1_b1 i]; exact hg1_1 (τ1 i),
    fun i => by dsimp [g2]; rw [hσ1_low 0 (by decide), hσ1_b2 i]; exact hg1_2 (τ2 i),
    ?_, ?_, ?_, ?_⟩
  · intro i j hij; dsimp [g2]; rw [hσ1_b1, hσ1_b1]
    exact fin3_ite_of_ne_beq _ 1 0 2 (isCycleDist5 i j) (by decide) (by decide) (by decide)
      (hne1_b1 (τ1 i) (τ1 j) (τ1.injective.ne hij)) (hτ1 i j hij)
  · intro i j hij; dsimp [g2]; rw [hσ1_b2, hσ1_b2]
    exact fin3_ite_of_ne_beq _ 2 0 1 (isCycleDist5 i j) (by decide) (by decide) (by decide)
      (hne2_b2 (τ2 i) (τ2 j) (τ2.injective.ne hij)) (hτ2 i j hij)
  · intro x y hx1 hx4 hy1 hy4 hxy hc
    exact hg2.2 0 x y (fun e => by have := congrArg Fin.val e; dsimp at this; omega) hxy
      (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
      ⟨(hg2_0 x hx1 hx4).trans hc.symm, (hg2_0 x hx1 hx4).trans (hg2_0 y hy1 hy4).symm⟩
  · rw [← hdeg1_g1]
    refine card_bij (fun y _ => σ1 y) ?_ ?_ ?_
    · intro y hy; obtain ⟨_, hne, hgy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_univ _,
        fun e => hne (σ1.injective (e.trans (hσ1_low 1 (by decide)).symm)),
        by rw [← hσ1_low 1 (by decide)]; exact hgy⟩
    · intro y1 _ y2 _ e; exact σ1.injective e
    · intro z hz; obtain ⟨_, hne, hgz⟩ := mem_filter.mp hz
      exact ⟨σ1.symm z, mem_filter.mpr ⟨mem_univ _,
        fun e => hne (by rw [← σ1.apply_symm_apply z, e, hσ1_low 1 (by decide)]),
        by dsimp [g2]; rw [hσ1_low 1 (by decide), σ1.apply_symm_apply]; exact hgz⟩,
        σ1.apply_symm_apply z⟩

/-- **No monochromatic deficient edge in `K_15`**: in any symmetric triangle-free 3-colouring `g`
of `Fin 15`, no two vertices `u ≠ v` both having colour-`q` degree `4` can be joined by an edge of
colour `q`. -/
theorem no_mono_deficient_edge_15 {g : Fin 15 → Fin 15 → Fin 3}
    (hg : SymTriangleFree3 15 g) {u v : Fin 15} (huv : u ≠ v) (q : Fin 3)
    (hcol : g u v = q)
    (hdu : ((univ : Finset (Fin 15)).filter fun y => y ≠ u ∧ g u y = q).card = 4)
    (hdv : ((univ : Finset (Fin 15)).filter fun y => y ≠ v ∧ g v y = q).card = 4) :
    False := by
  obtain ⟨g1, hg1, hg1_0, hg1_1, hg1_2, hdeg1_g1⟩ := step01_perm15 hg huv q hcol hdu hdv
  obtain ⟨g2, hg2, hg2_0, hg2_1, hg2_2, hg2_c1, hg2_c2, hg2_b0, hdeg1_g2⟩ :=
    step2_perm15 hg1 hg1_0 hg1_1 hg1_2 hdeg1_g1
  -- Step 3: Ensure `{5..9}` has `2` colour-0 neighbours of `1` and `{10..14}` has `1` (swapping `1 ↔ 2` and blocks if `(1, 2)`).
  let T1 (h : Fin 15 → Fin 15 → Fin 3) : Finset (Fin 5) :=
    (univ : Finset (Fin 5)).filter fun i => h 1 ⟨5 + i.val, by omega⟩ = 0
  let T2 (h : Fin 15 → Fin 15 → Fin 3) : Finset (Fin 5) :=
    (univ : Finset (Fin 5)).filter fun i => h 1 ⟨10 + i.val, by omega⟩ = 0
  have hT_ind1 : ∀ i ∈ T1 g2, ∀ j ∈ T1 g2, i ≠ j → isCycleDist5 i j = false := by
    intro i hi j hj hij
    have hi0 := (mem_filter.mp hi).2; have hj0 := (mem_filter.mp hj).2
    have hcol' := hg2_c1 i j hij
    cases hcyc : isCycleDist5 i j
    · rfl
    · rw [hcyc, ite_bool_true rfl] at hcol'
      exact (hg2.2 1 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        ⟨hi0.trans hcol'.symm, hi0.trans hj0.symm⟩).elim
  have hT_ind2 : ∀ i ∈ T2 g2, ∀ j ∈ T2 g2, i ≠ j → isCycleDist5 i j = false := by
    intro i hi j hj hij
    have hi0 := (mem_filter.mp hi).2; have hj0 := (mem_filter.mp hj).2
    have hcol' := hg2_c2 i j hij
    cases hcyc : isCycleDist5 i j
    · rfl
    · rw [hcyc, ite_bool_true rfl] at hcol'
      exact (hg2.2 1 ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        ⟨hi0.trans hcol'.symm, hi0.trans hj0.symm⟩).elim
  have hT1_le := c5_indep_card_le_two (T1 g2) hT_ind1
  have hT2_le := c5_indep_card_le_two (T2 g2) hT_ind2
  have hpart15 : ((univ : Finset (Fin 15)).filter fun y => y ≠ 1 ∧ g2 1 y = 0) =
      insert 0 ((T1 g2).image (fun i : Fin 5 => (⟨5 + i.val, by omega⟩ : Fin 15)) ∪
        (T2 g2).image (fun i : Fin 5 => (⟨10 + i.val, by omega⟩ : Fin 15))) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_image, T1, T2]
    constructor
    · rintro ⟨hne1, hgy⟩
      by_cases hy0 : y.val = 0
      · exact Or.inl (Fin.ext hy0)
      · by_cases hy4 : y.val ≤ 4
        · exact (hg2_b0 1 y (by decide) (by decide) (by omega) hy4 hne1.symm hgy).elim
        · by_cases hy9 : y.val ≤ 9
          · refine Or.inr (Or.inl ⟨⟨y.val - 5, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩)
            convert hgy using 2; ext; dsimp; omega
          · refine Or.inr (Or.inr ⟨⟨y.val - 10, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩)
            convert hgy using 2; ext; dsimp; omega
    · rintro (rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨by decide, by rw [hg2.1]; exact hg2_0 1 (by decide) (by decide)⟩
      · exact ⟨by intro e; have := congrArg Fin.val e; dsimp at this; omega, hi⟩
      · exact ⟨by intro e; have := congrArg Fin.val e; dsimp at this; omega, hi⟩
  have hT_sum : 1 + (T1 g2).card + (T2 g2).card = 4 := by
    rw [hpart15] at hdeg1_g2
    rw [card_insert_of_notMem (by
          simp only [mem_union, mem_image, not_or]
          exact ⟨by rintro ⟨i, _, h⟩; have := congrArg Fin.val h; dsimp at this; omega,
                 by rintro ⟨i, _, h⟩; have := congrArg Fin.val h; dsimp at this; omega⟩),
        card_union_of_disjoint (disjoint_left.mpr fun x hx1 hx2 => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
          obtain ⟨j, _, h⟩ := mem_image.mp hx2
          have := congrArg Fin.val h; dsimp at this; omega),
        card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)),
        card_image_of_injective _ (fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
      at hdeg1_g2
    omega
  -- Produce `g3` with `(T1 g3).card = 2` and `(T2 g3).card = 1`.
  have hex_g3 : ∃ g3 : Fin 15 → Fin 15 → Fin 3,
      SymTriangleFree3 15 g3 ∧
      (∀ x : Fin 15, 1 ≤ x.val → x.val ≤ 4 → g3 0 x = 0) ∧
      (∀ i : Fin 5, g3 0 ⟨5 + i.val, by omega⟩ = 1) ∧
      (∀ i : Fin 5, g3 0 ⟨10 + i.val, by omega⟩ = 2) ∧
      (∀ i j : Fin 5, i ≠ j → g3 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩ =
        if isCycleDist5 i j then 0 else 2) ∧
      (∀ i j : Fin 5, i ≠ j → g3 ⟨10 + i.val, by omega⟩ ⟨10 + j.val, by omega⟩ =
        if isCycleDist5 i j then 0 else 1) ∧
      (∀ x y : Fin 15, 1 ≤ x.val → x.val ≤ 4 → 1 ≤ y.val → y.val ≤ 4 → x ≠ y → g3 x y ≠ 0) ∧
      (T1 g3).card = 2 ∧ (T2 g3).card = 1 ∧
      (∀ y : Fin 15, 5 ≤ y.val → (g3 1 y = 0 ↔
        (∃ i ∈ T1 g3, y = ⟨5 + i.val, by omega⟩) ∨ (∃ i ∈ T2 g3, y = ⟨10 + i.val, by omega⟩))) := by
    by_cases h21 : (T1 g2).card = 2
    · refine ⟨g2, hg2, hg2_0, hg2_1, hg2_2, hg2_c1, hg2_c2, hg2_b0, h21, by omega, ?_⟩
      intro y hy5
      constructor
      · intro hgy
        by_cases hy9 : y.val ≤ 9
        · refine Or.inl ⟨⟨y.val - 5, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          convert hgy using 2; ext; dsimp; omega
        · refine Or.inr ⟨⟨y.val - 10, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          convert hgy using 2; ext; dsimp; omega
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact (mem_filter.mp hi).2
        · exact (mem_filter.mp hi).2
    · have hc1 : (T1 g2).card = 1 := by omega
      have hc2 : (T2 g2).card = 2 := by omega
      let g3 : Fin 15 → Fin 15 → Fin 3 :=
        fun x y => Equiv.swap (1 : Fin 3) 2 (g2 (swapBlocks15 x) (swapBlocks15 y))
      have hsw_low := swapBlocks15_low
      have hsw_b1 := swapBlocks15_b1
      have hsw_b2 := swapBlocks15_b2
      have hT1_eq : T1 g3 = T2 g2 := by
        ext i; simp only [T1, T2, mem_filter, mem_univ, true_and, g3]
        rw [hsw_low 1 (by decide), hsw_b1 i]
        generalize g2 1 ⟨10 + i.val, by omega⟩ = q'
        fin_cases q' <;> decide
      have hT2_eq : T2 g3 = T1 g2 := by
        ext i; simp only [T1, T2, mem_filter, mem_univ, true_and, g3]
        rw [hsw_low 1 (by decide), hsw_b2 i]
        generalize g2 1 ⟨5 + i.val, by omega⟩ = q'
        fin_cases q' <;> decide
      refine ⟨g3, (hg2.comp_perm swapBlocks15).comp_colorPerm (Equiv.swap 1 2),
        fun x h1 h4 => by
          dsimp [g3]; rw [hsw_low 0 (by decide), hsw_low x h4, hg2_0 x h1 h4]; decide,
        fun i => by dsimp [g3]; rw [hsw_low 0 (by decide), hsw_b1 i, hg2_2 i]; decide,
        fun i => by dsimp [g3]; rw [hsw_low 0 (by decide), hsw_b2 i, hg2_1 i]; decide,
        fun i j hij => by
          dsimp [g3]; rw [hsw_b1 i, hsw_b1 j, hg2_c2 i j hij]
          cases isCycleDist5 i j <;> decide,
        fun i j hij => by
          dsimp [g3]; rw [hsw_b2 i, hsw_b2 j, hg2_c1 i j hij]
          cases isCycleDist5 i j <;> decide,
        fun x y hx1 hx4 hy1 hy4 hxy => by
          dsimp [g3]; rw [hsw_low x hx4, hsw_low y hy4]
          exact swap12_ne_zero _ (hg2_b0 x y hx1 hx4 hy1 hy4 hxy),
        by rw [hT1_eq, hc2], by rw [hT2_eq, hc1], ?_⟩
      intro y hy5
      constructor
      · intro hgy
        by_cases hy9 : y.val ≤ 9
        · refine Or.inl ⟨⟨y.val - 5, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          convert hgy using 2; ext; dsimp; omega
        · refine Or.inr ⟨⟨y.val - 10, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩,
            Fin.ext (by dsimp; omega)⟩
          convert hgy using 2; ext; dsimp; omega
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact (mem_filter.mp hi).2
        · exact (mem_filter.mp hi).2
  obtain ⟨g3, hg3, hg3_0, hg3_1, hg3_2, hg3_c1, hg3_c2, hg3_b0, hT1_2, hT2_1, hg3_1y⟩ := hex_g3
  have hT1_ind3 : ∀ i ∈ T1 g3, ∀ j ∈ T1 g3, i ≠ j → isCycleDist5 i j = false := by
    intro i hi j hj hij
    have hi0 := (mem_filter.mp hi).2; have hj0 := (mem_filter.mp hj).2
    have hcol' := hg3_c1 i j hij
    cases hcyc : isCycleDist5 i j
    · rfl
    · rw [hcyc, ite_bool_true rfl] at hcol'
      exact (hg3.2 1 ⟨5 + i.val, by omega⟩ ⟨5 + j.val, by omega⟩
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        (by intro e; exact hij (Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)))
        (by intro e; have := congrArg Fin.val e; dsimp at this; omega)
        ⟨hi0.trans hcol'.symm, hi0.trans hj0.symm⟩).elim
  obtain ⟨δ1, hδ1_cyc, hδ1_mem⟩ := dihedral5_two (T1 g3) hT1_2 hT1_ind3
  obtain ⟨δ2, hδ2_cyc, hδ2_mem⟩ := dihedral5_one (T2 g3) hT2_1
  -- Step 4: `S_3` on `{2, 3, 4}` to set `g (2, 3) = 1` and `g (2, 4) = 2`.
  obtain ⟨τ3, hτ3_01, hτ3_02⟩ := tri3_perm
    (h := fun i j => g3 ⟨2 + i.val, by omega⟩ ⟨2 + j.val, by omega⟩ == 2)
    (fun i j => by rw [hg3.1])
    (fun ⟨e12, e13⟩ =>
      hg3.2 2 3 4 (by decide) (by decide) (by decide)
        ⟨fin3_eq_of_ne_beq _ _ 0 2 (by decide)
          (hg3_b0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
          (hg3_b0 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)) e12,
         fin3_eq_of_ne_beq _ _ 0 2 (by decide)
          (hg3_b0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
          (hg3_b0 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)) e13⟩)
  let σ3 : Equiv.Perm (Fin 15) :=
    (liftPermBlock 2 (by decide) τ3).trans
      ((liftPermBlock 5 (by decide) δ1).trans (liftPermBlock 10 (by decide) δ2))
  have hσ3_01 : ∀ x : Fin 15, x.val ≤ 1 → σ3 x = x := fun x hx => by
    dsimp [σ3]
    rw [liftPermBlock_outside 2 _ _ _ (by omega),
        liftPermBlock_outside 5 _ _ _ (by omega),
        liftPermBlock_outside 10 _ _ _ (by omega)]
  have hσ3_b0 : ∀ i : Fin 3, σ3 ⟨2 + i.val, by omega⟩ = ⟨2 + (τ3 i).val, by have := (τ3 i).isLt; omega⟩ := by
    intro i; dsimp [σ3]
    rw [liftPermBlock_inside 2 _ τ3 i,
        liftPermBlock_outside 5 _ _ _ (by have := (τ3 i).isLt; dsimp; omega),
        liftPermBlock_outside 10 _ _ _ (by have := (τ3 i).isLt; dsimp; omega)]
  have hσ3_b1 : ∀ i : Fin 5, σ3 ⟨5 + i.val, by omega⟩ = ⟨5 + (δ1 i).val, by have := (δ1 i).isLt; omega⟩ := by
    intro i; dsimp [σ3]
    rw [liftPermBlock_outside 2 _ _ _ (by dsimp; omega),
        liftPermBlock_inside 5 _ δ1 i,
        liftPermBlock_outside 10 _ _ _ (by have := (δ1 i).isLt; dsimp; omega)]
  have hσ3_b2 : ∀ i : Fin 5, σ3 ⟨10 + i.val, by omega⟩ = ⟨10 + (δ2 i).val, by have := (δ2 i).isLt; omega⟩ := by
    intro i; dsimp [σ3]
    rw [liftPermBlock_outside 2 _ _ _ (by dsimp; omega),
        liftPermBlock_outside 5 _ _ _ (by dsimp; omega),
        liftPermBlock_inside 10 _ δ2 i]
  let gf : Fin 15 → Fin 15 → Fin 3 := fun x y => g3 (σ3 x) (σ3 y)
  have hgf : SymTriangleFree3 15 gf := hg3.comp_perm σ3
  obtain ⟨t, hchk⟩ := check_k15_deficient_normal
  refine checkKTree_sound (by decide) hgf t initDom15 hchk ?_
  intro x y hxy
  rw [initDom15_hasBit_eq x y hxy]
  have hdist_add : ∀ (off : ℕ) (i j : Fin 5),
      (Nat.dist (off + i.val) (off + j.val) == 1 || Nat.dist (off + i.val) (off + j.val) == 4) =
        isCycleDist5 i j := by
    intro off i j; simp [isCycleDist5, Nat.dist_add_add_left]
  have hσ3_14 : ∀ z : Fin 15, 1 ≤ z.val → z.val ≤ 4 → 1 ≤ (σ3 z).val ∧ (σ3 z).val ≤ 4 := by
    intro z hz1 hz4
    by_cases hz_one : z.val = 1
    · have ez : z = 1 := Fin.ext hz_one
      rw [ez, hσ3_01 1 (by decide)]; decide
    · have ez : z = ⟨2 + (z.val - 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [ez, hσ3_b0 ⟨z.val - 2, by omega⟩]
      have := (τ3 ⟨z.val - 2, by omega⟩).isLt
      dsimp; omega
  unfold normal15Allow
  by_cases hc1 : ((x.val == 0 && (1 ≤ y.val && y.val ≤ 4)) ||
      (y.val == 0 && (1 ≤ x.val && x.val ≤ 4))) = true
  · rw [ite_bool_true hc1]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc1
    rcases hc1 with ⟨hx0, hy1, hy4⟩ | ⟨hy0, hx1, hx4⟩
    · have ex : x = 0 := Fin.ext hx0
      have ⟨hs1, hs4⟩ := hσ3_14 y hy1 hy4
      dsimp [gf]; rw [ex, hσ3_01 0 (by decide), hg3_0 (σ3 y) hs1 hs4]; rfl
    · have ey : y = 0 := Fin.ext hy0
      have ⟨hs1, hs4⟩ := hσ3_14 x hx1 hx4
      rw [hgf.1]; dsimp [gf]; rw [ey, hσ3_01 0 (by decide), hg3_0 (σ3 x) hs1 hs4]; rfl
  · rw [ite_bool_false hc1]
    by_cases hc2 : ((x.val == 0 && (5 ≤ y.val && y.val ≤ 9)) ||
        (y.val == 0 && (5 ≤ x.val && x.val ≤ 9))) = true
    · rw [ite_bool_true hc2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc2
      rcases hc2 with ⟨hx0, hy5, hy9⟩ | ⟨hy0, hx5, hx9⟩
      · have ex : x = 0 := Fin.ext hx0
        have ey : y = ⟨5 + (y.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp [gf]; rw [ex, ey, hσ3_01 0 (by decide), hσ3_b1 ⟨y.val - 5, by omega⟩, hg3_1]; rfl
      · have ey : y = 0 := Fin.ext hy0
        have ex : x = ⟨5 + (x.val - 5), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hgf.1]; dsimp [gf]; rw [ey, ex, hσ3_01 0 (by decide), hσ3_b1 ⟨x.val - 5, by omega⟩, hg3_1]; rfl
    · rw [ite_bool_false hc2]
      by_cases hc3 : ((x.val == 0 && (10 ≤ y.val && y.val ≤ 14)) ||
          (y.val == 0 && (10 ≤ x.val && x.val ≤ 14))) = true
      · rw [ite_bool_true hc3]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc3
        rcases hc3 with ⟨hx0, hy10, hy14⟩ | ⟨hy0, hx10, hx14⟩
        · have ex : x = 0 := Fin.ext hx0
          have ey : y = ⟨10 + (y.val - 10), by omega⟩ := Fin.ext (by dsimp; omega)
          dsimp [gf]; rw [ex, ey, hσ3_01 0 (by decide), hσ3_b2 ⟨y.val - 10, by omega⟩, hg3_2]; rfl
        · have ey : y = 0 := Fin.ext hy0
          have ex : x = ⟨10 + (x.val - 10), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hgf.1]; dsimp [gf]; rw [ey, ex, hσ3_01 0 (by decide), hσ3_b2 ⟨x.val - 10, by omega⟩, hg3_2]; rfl
      · rw [ite_bool_false hc3]
        by_cases hc4 : (1 ≤ x.val && x.val ≤ 4 && (1 ≤ y.val && y.val ≤ 4)) = true
        · rw [ite_bool_true hc4]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc4
          have ⟨hsx1, hsx4⟩ := hσ3_14 x hc4.1.1 hc4.1.2
          have ⟨hsy1, hsy4⟩ := hσ3_14 y hc4.2.1 hc4.2.2
          have hgf_ne0 : gf x y ≠ 0 := hg3_b0 (σ3 x) (σ3 y) hsx1 hsx4 hsy1 hsy4 (σ3.injective.ne hxy)
          have h23 : gf 2 3 = 1 := by
            have hne0 : gf 2 3 ≠ 0 := hg3_b0 _ _ (hσ3_14 2 (by decide) (by decide)).1
              (hσ3_14 2 (by decide) (by decide)).2 (hσ3_14 3 (by decide) (by decide)).1
              (hσ3_14 3 (by decide) (by decide)).2 (σ3.injective.ne (by decide))
            have hb : (gf 2 3 == 2) = false := by
              dsimp [gf]
              rw [show (2 : Fin 15) = ⟨2 + (0 : Fin 3).val, by omega⟩ from rfl,
                  show (3 : Fin 15) = ⟨2 + (1 : Fin 3).val, by omega⟩ from rfl,
                  hσ3_b0 0, hσ3_b0 1]
              exact hτ3_01
            exact fin3_eq_one_of_ne0_nbeq2 _ hne0 hb
          have h24 : gf 2 4 = 2 := by
            have hb : (gf 2 4 == 2) = true := by
              dsimp [gf]
              rw [show (2 : Fin 15) = ⟨2 + (0 : Fin 3).val, by omega⟩ from rfl,
                  show (4 : Fin 15) = ⟨2 + (2 : Fin 3).val, by omega⟩ from rfl,
                  hσ3_b0 0, hσ3_b0 2]
              exact hτ3_02
            exact fin3_eq_two_of_beq2 _ hb
          by_cases hp23 : ((x.val == 2 && y.val == 3) || (x.val == 3 && y.val == 2)) = true
          · rw [ite_bool_true hp23]
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp23
            rcases hp23 with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have ex : x = 2 := Fin.ext hx; have ey : y = 3 := Fin.ext hy
              rw [ex, ey, h23]; rfl
            · have ex : x = 3 := Fin.ext hx; have ey : y = 2 := Fin.ext hy
              rw [hgf.1, ey, ex, h23]; rfl
          · rw [ite_bool_false hp23]
            by_cases hp24 : ((x.val == 2 && y.val == 4) || (x.val == 4 && y.val == 2)) = true
            · rw [ite_bool_true hp24]
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp24
              rcases hp24 with ⟨hx, hy⟩ | ⟨hx, hy⟩
              · have ex : x = 2 := Fin.ext hx; have ey : y = 4 := Fin.ext hy
                rw [ex, ey, h24]; rfl
              · have ex : x = 4 := Fin.ext hx; have ey : y = 2 := Fin.ext hy
                rw [hgf.1, ey, ex, h24]; rfl
            · rw [ite_bool_false hp24]
              exact fin3_bne_zero_of_ne _ hgf_ne0
        · rw [ite_bool_false hc4]
          by_cases hc5 : (5 ≤ x.val && x.val ≤ 9 && (5 ≤ y.val && y.val ≤ 9)) = true
          · rw [ite_bool_true hc5]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc5
            rcases hc5 with ⟨⟨hx5, hx9⟩, hy5, hy9⟩
            let ix : Fin 5 := ⟨x.val - 5, by omega⟩
            let iy : Fin 5 := ⟨y.val - 5, by omega⟩
            have ex : x = ⟨5 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
            have ey : y = ⟨5 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
            have hxv : x.val = 5 + ix.val := by dsimp [ix]; omega
            have hyv : y.val = 5 + iy.val := by dsimp [iy]; omega
            have hne_i : ix ≠ iy := fun e => hxy (ex.trans ((congrArg (fun t : Fin 5 => (⟨5 + t.val, by omega⟩ : Fin 15)) e).trans ey.symm))
            have hgf_eq : gf x y = if isCycleDist5 ix iy then 0 else 2 := by
              dsimp only [gf]
              have hsx : σ3 x = ⟨5 + (δ1 ix).val, by have := (δ1 ix).isLt; omega⟩ :=
                (congrArg σ3 ex).trans (hσ3_b1 ix)
              have hsy : σ3 y = ⟨5 + (δ1 iy).val, by have := (δ1 iy).isLt; omega⟩ :=
                (congrArg σ3 ey).trans (hσ3_b1 iy)
              rw [congrArg₂ g3 hsx hsy,
                  hg3_c1 (δ1 ix) (δ1 iy) (δ1.injective.ne hne_i), hδ1_cyc ix iy hne_i]
            rw [hgf_eq, hxv, hyv, hdist_add 5 ix iy]
            cases isCycleDist5 ix iy <;> rfl
          · rw [ite_bool_false hc5]
            by_cases hc6 : (10 ≤ x.val && x.val ≤ 14 && (10 ≤ y.val && y.val ≤ 14)) = true
            · rw [ite_bool_true hc6]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc6
              rcases hc6 with ⟨⟨hx10, hx14⟩, hy10, hy14⟩
              let ix : Fin 5 := ⟨x.val - 10, by omega⟩
              let iy : Fin 5 := ⟨y.val - 10, by omega⟩
              have ex : x = ⟨10 + ix.val, by omega⟩ := Fin.ext (by dsimp [ix]; omega)
              have ey : y = ⟨10 + iy.val, by omega⟩ := Fin.ext (by dsimp [iy]; omega)
              have hxv : x.val = 10 + ix.val := by dsimp [ix]; omega
              have hyv : y.val = 10 + iy.val := by dsimp [iy]; omega
              have hne_i : ix ≠ iy := fun e => hxy (ex.trans ((congrArg (fun t : Fin 5 => (⟨10 + t.val, by omega⟩ : Fin 15)) e).trans ey.symm))
              have hgf_eq : gf x y = if isCycleDist5 ix iy then 0 else 1 := by
                dsimp only [gf]
                have hsx : σ3 x = ⟨10 + (δ2 ix).val, by have := (δ2 ix).isLt; omega⟩ :=
                  (congrArg σ3 ex).trans (hσ3_b2 ix)
                have hsy : σ3 y = ⟨10 + (δ2 iy).val, by have := (δ2 iy).isLt; omega⟩ :=
                  (congrArg σ3 ey).trans (hσ3_b2 iy)
                rw [congrArg₂ g3 hsx hsy,
                    hg3_c2 (δ2 ix) (δ2 iy) (δ2.injective.ne hne_i), hδ2_cyc ix iy hne_i]
              rw [hgf_eq, hxv, hyv, hdist_add 10 ix iy]
              cases isCycleDist5 ix iy <;> rfl
            · rw [ite_bool_false hc6]
              by_cases hc7 : ((x.val == 1 && (5 ≤ y.val && y.val ≤ 14)) ||
                  (y.val == 1 && (5 ≤ x.val && x.val ≤ 14))) = true
              · rw [ite_bool_true hc7]
                simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc7
                have h1z : ∀ z : Fin 15, 5 ≤ z.val →
                    (gf 1 z = 0 ↔ (z.val = 5 ∨ z.val = 7 ∨ z.val = 10)) := by
                  intro z hz5
                  dsimp [gf]; rw [hσ3_01 1 (by decide)]
                  by_cases hz9 : z.val ≤ 9
                  · let iz : Fin 5 := ⟨z.val - 5, by omega⟩
                    have ez : z = ⟨5 + iz.val, by omega⟩ := Fin.ext (by dsimp [iz]; omega)
                    rw [ez, hσ3_b1 iz]
                    have hm := hδ1_mem iz
                    simp only [T1, mem_filter, mem_univ, true_and] at hm
                    rw [hm]
                    constructor
                    · rintro (h | h) <;> { have := congrArg Fin.val h; dsimp [iz] at this; omega }
                    · rintro (h | h | h)
                      · left; ext; dsimp [iz]; omega
                      · right; ext; dsimp [iz]; omega
                      · dsimp [iz] at h; omega
                  · let iz : Fin 5 := ⟨z.val - 10, by omega⟩
                    have ez : z = ⟨10 + iz.val, by omega⟩ := Fin.ext (by dsimp [iz]; omega)
                    rw [ez, hσ3_b2 iz]
                    have hm := hδ2_mem iz
                    simp only [T2, mem_filter, mem_univ, true_and] at hm
                    rw [hm]
                    constructor
                    · intro h; have := congrArg Fin.val h; dsimp [iz] at this; omega
                    · rintro (h | h | h)
                      · dsimp [iz] at h; omega
                      · dsimp [iz] at h; omega
                      · ext; dsimp [iz]; omega
                rcases hc7 with ⟨hx1, hy5, hy14⟩ | ⟨hy1, hx5, hx14⟩
                · simp only [hx1, beq_self_eq_true, ↓reduceIte]
                  have ex : x = 1 := Fin.ext hx1
                  rw [ex]
                  by_cases hv : (y.val == 5 || y.val == 7 || y.val == 10) = true
                  · rw [ite_bool_true hv]
                    have hvy : y.val = 5 ∨ y.val = 7 ∨ y.val = 10 := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hv; tauto
                    rw [(h1z y hy5).mpr hvy]; rfl
                  · rw [ite_bool_false hv]
                    have hnvy : ¬ (y.val = 5 ∨ y.val = 7 ∨ y.val = 10) := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hv; tauto
                    exact fin3_bne_zero_of_ne _ (fun e => hnvy ((h1z y hy5).mp e))
                · have hne1x : ¬ (x.val == 1) = true := by simp; omega
                  simp only [hne1x, Bool.false_eq_true, ↓reduceIte]
                  have ey : y = 1 := Fin.ext hy1
                  rw [hgf.1, ey]
                  by_cases hv : (x.val == 5 || x.val == 7 || x.val == 10) = true
                  · rw [ite_bool_true hv]
                    have hvx : x.val = 5 ∨ x.val = 7 ∨ x.val = 10 := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hv; tauto
                    rw [(h1z x hx5).mpr hvx]; rfl
                  · rw [ite_bool_false hv]
                    have hnvx : ¬ (x.val = 5 ∨ x.val = 7 ∨ x.val = 10) := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hv; tauto
                    exact fin3_bne_zero_of_ne _ (fun e => hnvx ((h1z x hx5).mp e))
              · rw [ite_bool_false hc7]

/-- The unique deficient colour of vertex `x : Fin 15` in a symmetric triangle-free 3-colouring
`g` of `Fin 15` (the colour in which `x` has degree `4` rather than `5`). -/
def defCol15 (g : Fin 15 → Fin 15 → Fin 3) (x : Fin 15) : Fin 3 :=
  if ((univ : Finset (Fin 15)).filter fun y => y ≠ x ∧ g x y = 0).card = 4 then 0
  else if ((univ : Finset (Fin 15)).filter fun y => y ≠ x ∧ g x y = 1).card = 4 then 1
  else 2

theorem card_defCol15_eq_four {g : Fin 15 → Fin 15 → Fin 3}
    (hg : SymTriangleFree3 15 g) (x : Fin 15) :
    ((univ : Finset (Fin 15)).filter fun y => y ≠ x ∧ g x y = defCol15 g x).card = 4 := by
  have d0 := deg3_le_five hg x 0
  have d1 := deg3_le_five hg x 1
  have d2 := deg3_le_five hg x 2
  have sm := sum_deg3_eq g x
  unfold defCol15
  split_ifs with h0 h1
  · exact h0
  · exact h1
  · omega

/-- **Unique extension of triangle-free 3-colourings of `K_15` to `K_16`**: every symmetric
triangle-free 3-colouring `g` of `Fin 15` extends (by joining a `16`-th vertex to each `x : Fin 15`
in colour `defCol15 g x`) to a symmetric triangle-free 3-colouring of `Fin 16`. -/
theorem clebsch15_extends {g : Fin 15 → Fin 15 → Fin 3}
    (hg : SymTriangleFree3 15 g) :
    ∃ g16 : Fin 16 → Fin 16 → Fin 3, SymTriangleFree3 16 g16 ∧
      ∀ x y : Fin 15, x ≠ y → g16 x.castSucc y.castSucc = g x y := by
  let g16 : Fin 16 → Fin 16 → Fin 3 := fun a b =>
    if ha : a.val < 15 then
      if hb : b.val < 15 then g ⟨a.val, ha⟩ ⟨b.val, hb⟩
      else defCol15 g ⟨a.val, ha⟩
    else
      if hb : b.val < 15 then defCol15 g ⟨b.val, hb⟩
      else 0
  refine ⟨g16, ⟨?_, ?_⟩, fun x y _ => by simp [g16, x.isLt, y.isLt]⟩
  · intro a b
    by_cases ha : a.val < 15 <;> by_cases hb : b.val < 15
    · simp [g16, ha, hb, hg.1]
    · simp [g16, ha, hb]
    · simp [g16, ha, hb]
    · simp [g16, ha, hb]
  · intro a b z hab hbz haz ⟨h1, h2⟩
    by_cases ha : a.val < 15 <;> by_cases hb : b.val < 15 <;> by_cases hz : z.val < 15
    · simp only [g16, ha, hb, hz, ↓reduceDIte] at h1 h2
      exact hg.2 ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨z.val, hz⟩
        (fun e => hab (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) e)))
        (fun e => hbz (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) e)))
        (fun e => haz (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) e))) ⟨h1, h2⟩
    · -- z = 15, a < 15, b < 15
      simp only [g16, ha, hb, hz, ↓reduceDIte] at h1 h2
      have hne : (⟨a.val, ha⟩ : Fin 15) ≠ ⟨b.val, hb⟩ :=
        fun e => hab (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) e))
      let q := g ⟨a.val, ha⟩ ⟨b.val, hb⟩
      have hda : defCol15 g ⟨a.val, ha⟩ = q := h2.symm
      have hdb : defCol15 g ⟨b.val, hb⟩ = q := h1.symm
      have ca := card_defCol15_eq_four hg ⟨a.val, ha⟩
      have cb := card_defCol15_eq_four hg ⟨b.val, hb⟩
      rw [hda] at ca; rw [hdb] at cb
      exact no_mono_deficient_edge_15 hg hne q rfl ca cb
    · -- b = 15, a < 15, z < 15
      simp only [g16, ha, hb, hz, ↓reduceDIte] at h1 h2
      have hne : (⟨a.val, ha⟩ : Fin 15) ≠ ⟨z.val, hz⟩ :=
        fun e => haz (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) e))
      let q := g ⟨a.val, ha⟩ ⟨z.val, hz⟩
      have hda : defCol15 g ⟨a.val, ha⟩ = q := h2
      have hdz : defCol15 g ⟨z.val, hz⟩ = q := h1.symm.trans h2
      have ca := card_defCol15_eq_four hg ⟨a.val, ha⟩
      have cz := card_defCol15_eq_four hg ⟨z.val, hz⟩
      rw [hda] at ca; rw [hdz] at cz
      exact no_mono_deficient_edge_15 hg hne q rfl ca cz
    · exfalso; apply hbz; ext; omega
    · -- a = 15, b < 15, z < 15
      simp only [g16, ha, hb, hz, ↓reduceDIte] at h1 h2
      have hne : (⟨b.val, hb⟩ : Fin 15) ≠ ⟨z.val, hz⟩ :=
        fun e => hbz (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) e))
      let q := g ⟨b.val, hb⟩ ⟨z.val, hz⟩
      have hdb : defCol15 g ⟨b.val, hb⟩ = q := h1
      have hdz : defCol15 g ⟨z.val, hz⟩ = q := h2.symm.trans h1
      have cb := card_defCol15_eq_four hg ⟨b.val, hb⟩
      have cz := card_defCol15_eq_four hg ⟨z.val, hz⟩
      rw [hdb] at cb; rw [hdz] at cz
      exact no_mono_deficient_edge_15 hg hne q rfl cb cz
    · exfalso; apply haz; ext; omega
    · exfalso; apply hab; ext; omega
    · exfalso; apply hab; ext; omega

/-- **Embedding of triangle-free 3-colourings of `K_15` into `clebschT16` or `clebschU16`**:
every symmetric triangle-free 3-colouring `g` of `Fin 15` embeds fixed-colour-preservingly into
`clebschT16` or `clebschU16`. -/
theorem clebsch15_embeds {g : Fin 15 → Fin 15 → Fin 3}
    (hg : SymTriangleFree3 15 g) :
    ∃ φ : Fin 15 ↪ Fin 16,
      (∀ x y : Fin 15, x ≠ y → g x y = clebschT16 (φ x) (φ y)) ∨
      (∀ x y : Fin 15, x ≠ y → g x y = clebschU16 (φ x) (φ y)) := by
  obtain ⟨g16, hg16, hrestr⟩ := clebsch15_extends hg
  obtain ⟨σ, hT | hU⟩ := clebsch16_classification hg16
  · refine ⟨Fin.castSuccEmb.trans σ.toEmbedding, Or.inl fun x y hxy => ?_⟩
    rw [← hrestr x y hxy]
    exact hT x.castSucc y.castSucc (Fin.castSucc_injective 15 |>.ne hxy)
  · refine ⟨Fin.castSuccEmb.trans σ.toEmbedding, Or.inr fun x y hxy => ?_⟩
    rw [← hrestr x y hxy]
    exact hU x.castSucc y.castSucc (Fin.castSucc_injective 15 |>.ne hxy)

end ClassicalSchur.Clebsch16
