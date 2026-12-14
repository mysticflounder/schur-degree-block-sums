/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Checker

@[expose] public section

/-!
# Checking a large refutation tree in separately kernel-checked pieces

One `decide +kernel` evaluation of `checkHTree` on a tree with thousands of nodes needs more
memory than a Lean worker has. This module splits such a check into pieces.

A *piece* is an `HTree` in which some subtrees are replaced by *holes*: a hole is a node
`.deadRow (holeBase + i)`. `checkHTree d` accepts `.deadRow x` only if `x < d.V`, and the initial
domain of every model here has `V = 34 − k ≤ 30`, far below `holeBase`. Soundness does not rest on
this: `graft` replaces every hole before `checkHTree` is applied. A *hole list*
`holes : List (Dom4 × HTree)` records, for hole `i`, the domain `D` that the evaluation reaches at
the hole and the subtree `s` that belongs there.

* `checkHTreeG holes d t` evaluates `t` from `d` exactly as `checkHTree` does, except that it
  accepts hole `i` when the domain reached there is the domain recorded in entry `i` of `holes`.
* `graft holes t` replaces each hole `i` of `t` by the subtree recorded in entry `i` of `holes`.
* `checkHTreeG_graft`: if `checkHTreeG holes d t = true` and every entry `(D, s)` of `holes` has
  `checkHTree D s = true` (`HolesOk holes`), then `checkHTree d (graft holes t) = true`.

Each piece and each hole subtree is then its own `decide +kernel` theorem with a small tree.
`checkModelList_singleton_graft` starts the composition at the initial domain of a model.
-/

/-- The natural numbers; the same notation as Mathlib's, local to this core-only module. -/
local notation "ℕ" => Nat

namespace ClassicalSchur.TriangleRamseyFour62

deriving instance DecidableEq for Vec32
deriving instance DecidableEq for Dom4

/-- Hole `i` of a piece is the node `.deadRow (holeBase + i)`. `checkHTree d` accepts `.deadRow x`
only if `x < d.V`; the initial domain of each model here has `V ≤ 30`, far below `holeBase`. -/
def holeBase : ℕ := 1000

/-- Entry `i` of a hole list, or `none` past its end. -/
def holeLookup : List (Dom4 × HTree) → ℕ → Option (Dom4 × HTree)
  | [], _ => none
  | p :: _, 0 => some p
  | _ :: ps, i + 1 => holeLookup ps i

/-- Hole `i` accepts the domain `d` when entry `i` of `holes` exists and records the domain `d`. -/
def holeOk (holes : List (Dom4 × HTree)) (i : ℕ) (d : Dom4) : Bool :=
  match holeLookup holes i with
  | some p => decide (d = p.1)
  | none => false

/-- The subtree that `graft` puts into hole `i`: the tree recorded in entry `i` of `holes`, or
`.skip` past the end of the list. -/
def holeTree (holes : List (Dom4 × HTree)) (i : ℕ) : HTree :=
  match holeLookup holes i with
  | some p => p.2
  | none => .skip

/-- `checkHTree` with holes: the same evaluation of `t` from `d`, except that a node
`.deadRow x` with `holeBase ≤ x` is accepted exactly when `holeOk holes (x - holeBase)` accepts the
domain reached there. -/
def checkHTreeG (holes : List (Dom4 × HTree)) (d : Dom4) : HTree → Bool
  | .skip => false
  | .deadRow x =>
    if holeBase ≤ x then holeOk holes (x - holeBase) d else checkHTree d (.deadRow x)
  | .degOver16 x c => checkHTree d (.degOver16 x c)
  | .excOver14 x => checkHTree d (.excOver14 x)
  | .subdegOver5 x q u c2 => checkHTree d (.subdegOver5 x q u c2)
  | .failContra10 x q sz coreLo => checkHTree d (.failContra10 x q sz coreLo)
  | .failContra16 x q sz coreLo coreHi => checkHTree d (.failContra16 x q sz coreLo coreHi)
  | .triStar x c next =>
    x < d.V && c < 4 && Dom4.withDom4 (d.applyTriStar x c) fun d' => checkHTreeG holes d' next
  | .deg16Clear x c next =>
    withNat (d.forced c x) fun fc =>
    x < d.V && c < 4 && pop32 fc == 16 &&
    Dom4.withDom4 (d.clearRowMask c x (kAnd (kAnd ((kShl 1 d.V) - 1) (compl32 fc))
      (compl32 (kShl 1 x)))) fun d' => checkHTreeG holes d' next
  | .exc14Clear x next =>
    withNat (d.exc.get x) fun e =>
    withNat (d.forced e x) fun fc =>
    x < d.V && e < 4 && pop32 fc == 14 &&
    Dom4.withDom4 (d.clearRowMask e x (kAnd (kAnd ((kShl 1 d.V) - 1) (compl32 fc))
      (compl32 (kShl 1 x)))) fun d' => checkHTreeG holes d' next
  | .subdeg5Clear x q u c2 next =>
    withNat (d.forced q x) fun fq =>
    withNat (d.forced c2 u) fun fc2 =>
    x < d.V && q < 4 && u < d.V && c2 < 4 && c2 != q &&
    kTestBit fq u && pop32 (kAnd fc2 fq) == 5 &&
    Dom4.withDom4 (d.clearRowMask c2 u (kAnd (kAnd fq (compl32 fc2)) (compl32 (kShl 1 u))))
      fun d' => checkHTreeG holes d' next
  | .failExc10 x q sz coreLo next =>
    withNat (d.exc.get x) fun e =>
    (e >= 5 || e == q) && checkFailCore d x q sz coreLo 0 &&
    Dom4.withDom4 (d.setExc x q) fun d' => checkHTreeG holes d' next
  | .failExc16 x q sz coreLo coreHi next =>
    withNat (d.exc.get x) fun e =>
    (e >= 5 || e == q) && checkFailCore d x q sz coreLo coreHi &&
    Dom4.withDom4 (d.setExc x q) fun d' => checkHTreeG holes d' next
  | .erase10 x q a b c sz coreLo next =>
    checkEraseStep d x q a b c sz coreLo 0 &&
    Dom4.withDom4 (d.clearEdge c a b) fun d' => checkHTreeG holes d' next
  | .erase16 x q a b c sz coreLo coreHi next =>
    checkEraseStep d x q a b c sz coreLo coreHi &&
    Dom4.withDom4 (d.clearEdge c a b) fun d' => checkHTreeG holes d' next
  | .splitEdge a b b0 b1 b2 b3 =>
    withNat (d.edgeDom a b) fun m =>
    a < b && b < d.V &&
    (!(kTestBit m 0) || Dom4.withDom4 (d.pinEdge a b 0) fun d' => checkHTreeG holes d' b0) &&
    (!(kTestBit m 1) || Dom4.withDom4 (d.pinEdge a b 1) fun d' => checkHTreeG holes d' b1) &&
    (!(kTestBit m 2) || Dom4.withDom4 (d.pinEdge a b 2) fun d' => checkHTreeG holes d' b2) &&
    (!(kTestBit m 3) || Dom4.withDom4 (d.pinEdge a b 3) fun d' => checkHTreeG holes d' b3)
  | .splitExc x e0 e1 e2 e3 e4 =>
    withNat (d.exc.get x) fun cur =>
    x < d.V &&
    (if cur < 5 && cur != 0 then true
      else Dom4.withDom4 (d.setExc x 0) fun d' => checkHTreeG holes d' e0) &&
    (if cur < 5 && cur != 1 then true
      else Dom4.withDom4 (d.setExc x 1) fun d' => checkHTreeG holes d' e1) &&
    (if cur < 5 && cur != 2 then true
      else Dom4.withDom4 (d.setExc x 2) fun d' => checkHTreeG holes d' e2) &&
    (if cur < 5 && cur != 3 then true
      else Dom4.withDom4 (d.setExc x 3) fun d' => checkHTreeG holes d' e3) &&
    (if cur < 5 && cur != 4 then true
      else Dom4.withDom4 (d.setExc x 4) fun d' => checkHTreeG holes d' e4)

/-- Replaces every hole `.deadRow x` (`holeBase ≤ x`) of `t` by `holeTree holes (x - holeBase)`;
every other node is kept. -/
def graft (holes : List (Dom4 × HTree)) : HTree → HTree
  | .skip => .skip
  | .deadRow x => if holeBase ≤ x then holeTree holes (x - holeBase) else .deadRow x
  | .degOver16 x c => .degOver16 x c
  | .excOver14 x => .excOver14 x
  | .subdegOver5 x q u c2 => .subdegOver5 x q u c2
  | .failContra10 x q sz coreLo => .failContra10 x q sz coreLo
  | .failContra16 x q sz coreLo coreHi => .failContra16 x q sz coreLo coreHi
  | .triStar x c next => .triStar x c (graft holes next)
  | .deg16Clear x c next => .deg16Clear x c (graft holes next)
  | .exc14Clear x next => .exc14Clear x (graft holes next)
  | .subdeg5Clear x q u c2 next => .subdeg5Clear x q u c2 (graft holes next)
  | .failExc10 x q sz coreLo next => .failExc10 x q sz coreLo (graft holes next)
  | .failExc16 x q sz coreLo coreHi next => .failExc16 x q sz coreLo coreHi (graft holes next)
  | .erase10 x q a b c sz coreLo next => .erase10 x q a b c sz coreLo (graft holes next)
  | .erase16 x q a b c sz coreLo coreHi next =>
    .erase16 x q a b c sz coreLo coreHi (graft holes next)
  | .splitEdge a b b0 b1 b2 b3 =>
    .splitEdge a b (graft holes b0) (graft holes b1) (graft holes b2) (graft holes b3)
  | .splitExc x e0 e1 e2 e3 e4 =>
    .splitExc x (graft holes e0) (graft holes e1) (graft holes e2) (graft holes e3)
      (graft holes e4)

/-- Every entry `(D, s)` of the hole list is accepted by `checkHTree`: `checkHTree D s = true`. -/
def HolesOk : List (Dom4 × HTree) → Prop
  | [] => True
  | (D, s) :: ps => checkHTree D s = true ∧ HolesOk ps

/-- Under `HolesOk holes`, each entry found by `holeLookup` is accepted by `checkHTree`. -/
theorem HolesOk.lookup :
    ∀ {holes : List (Dom4 × HTree)} {i : ℕ} {p : Dom4 × HTree},
      HolesOk holes → holeLookup holes i = some p → checkHTree p.1 p.2 = true
  | [], _, _, _, h => by simp [holeLookup] at h
  | (D, s) :: _, 0, p, hh, h => by
    simp only [holeLookup, Option.some.injEq] at h
    subst h
    exact hh.1
  | _ :: _, _ + 1, _, hh, h => HolesOk.lookup hh.2 h

/-- If a hole of `checkHTreeG` accepts `d`, the subtree grafted there is accepted from `d`. -/
theorem holeOk_graft {holes : List (Dom4 × HTree)} (hh : HolesOk holes) {i : ℕ} {d : Dom4}
    (h : holeOk holes i d = true) : checkHTree d (holeTree holes i) = true := by
  unfold holeOk at h
  unfold holeTree
  cases hl : holeLookup holes i with
  | none => simp [hl] at h
  | some p =>
    simp only [hl, decide_eq_true_eq] at h
    subst h
    exact hh.lookup hl

private theorem ite_true_imp {c : Prop} [Decidable c] {a b : Bool} (hab : a = true → b = true) :
    (if c then true else a) = true → (if c then true else b) = true := by
  by_cases hc : c
  · simp [hc]
  · simpa [hc] using hab

/-- Grafting: if the piece `t` is accepted from `d` by `checkHTreeG holes` and every entry of
`holes` is accepted by `checkHTree`, then `checkHTree` accepts `graft holes t` from `d`. -/
theorem checkHTreeG_graft {holes : List (Dom4 × HTree)} (hh : HolesOk holes) :
    ∀ (t : HTree) (d : Dom4), checkHTreeG holes d t = true → checkHTree d (graft holes t) = true := by
  intro t
  induction t with
  | skip => intro d h; simp [checkHTreeG] at h
  | deadRow x =>
    intro d h
    unfold checkHTreeG at h
    unfold graft
    by_cases hx : holeBase ≤ x
    · simp only [hx, ↓reduceIte] at h ⊢
      exact holeOk_graft hh h
    · simp only [hx, ↓reduceIte] at h ⊢
      exact h
  | degOver16 x c => intro d h; exact h
  | excOver14 x => intro d h; exact h
  | subdegOver5 x q u c2 => intro d h; exact h
  | failContra10 x q sz coreLo => intro d h; exact h
  | failContra16 x q sz coreLo coreHi => intro d h; exact h
  | triStar x c next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, Dom4.withDom4_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | deg16Clear x c next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | exc14Clear x next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | subdeg5Clear x q u c2 next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | failExc10 x q sz coreLo next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | failExc16 x q sz coreLo coreHi next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | erase10 x q a b c sz coreLo next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, Dom4.withDom4_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | erase16 x q a b c sz coreLo coreHi next ih =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, Dom4.withDom4_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih _ h.2⟩
  | splitEdge a b b0 b1 b2 b3 ih0 ih1 ih2 ih3 =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨⟨⟨⟨h0, h1.imp_right (ih0 _)⟩, h2.imp_right (ih1 _)⟩, h3.imp_right (ih2 _)⟩,
      h4.imp_right (ih3 _)⟩
  | splitExc x e0 e1 e2 e3 e4 ih0 ih1 ih2 ih3 ih4 =>
    intro d h
    simp only [checkHTreeG, checkHTree, graft, withNat_eq, Dom4.withDom4_eq,
      Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨⟨⟨⟨⟨h0, ite_true_imp (ih0 _) h1⟩, ite_true_imp (ih1 _) h2⟩, ite_true_imp (ih2 _) h3⟩,
      ite_true_imp (ih3 _) h4⟩, ite_true_imp (ih4 _) h5⟩

/-- The initial domain `initModelDom m` of model `m`, computed as `checkModelList` computes it:
`initModelDomStrict`, which forces the domain after every step so that kernel evaluation does
not build a deep chain of pending updates (`initModelDomK_eq`). -/
def initModelDomK (m : ModelSpec) : Dom4 := initModelDomStrict m

/-- `initModelDomK m` is `initModelDom m`. -/
theorem initModelDomK_eq (m : ModelSpec) : initModelDomK m = initModelDom m :=
  initModelDomStrict_eq m

/-- `checkModelList` on a nonempty pair of lists: the tree `t` must be accepted from
`initModelDom m`, and the rest of the lists must be accepted. -/
theorem checkModelList_cons (m : ModelSpec) (ms : List ModelSpec) (t : HTree) (ts : List HTree) :
    checkModelList (m :: ms) (t :: ts) = (checkHTree (initModelDom m) t && checkModelList ms ts) := by
  simp only [checkModelList, Dom4.withDom4_eq, initModelDomStrict_eq]

/-- A one-model list is accepted with the grafted tree `graft holes top` when the piece `top` is
accepted from the model's initial domain by `checkHTreeG holes` and every entry of `holes` is
accepted by `checkHTree`. -/
theorem checkModelList_singleton_graft {m : ModelSpec} {holes : List (Dom4 × HTree)} {top : HTree}
    (htop : checkHTreeG holes (initModelDomK m) top = true) (hh : HolesOk holes) :
    checkModelList [m] [graft holes top] = true := by
  rw [initModelDomK_eq] at htop
  rw [checkModelList_cons, checkHTreeG_graft hh top _ htop]
  rfl

end ClassicalSchur.TriangleRamseyFour62
