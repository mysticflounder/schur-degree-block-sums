/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.Ramsey

@[expose] public section

/-!
# Explicit `K_16` Clebsch colourings and sound kernel checker for `K_16` / `K_15` trees

Defines the two triangle-free 3-colourings of `K_16` — Greenwood–Gleason's untwisted colouring
`clebschU16` over `GF(16)` (`20` tricoloured tetrahedra) and Kalbfleisch–Stanton's twisted
colouring `clebschT16` (`4` tricoloured tetrahedra) — together with the bitmask domain `Dom3`,
decision tree `KTree`, Boolean checker `checkKTree`, and soundness theorem `checkKTree_sound`.
-/

namespace ClassicalSchur

open Finset

/-- Let `col` be a symmetric colouring of pairs with no
monochromatic triangle on `V ∪ {v}`, and let the pairs of `V` take at most
three colours `K`. For `i ∈ K`, the colour-`i` neighbourhood of `v` in `V`
has at most five points (`R₂(3) = 6`). The symmetry hypothesis `_hsymm` is
not used by the proof: `hno` is stated for the three points in every
order. -/
theorem card_nbhd_le_five {V : Finset ℕ} {v : ℕ} (hv : v ∉ V) (col : ℕ → ℕ → ℕ)
    (_hsymm : ∀ x y, col x y = col y x) {K : Finset ℕ} (hK : K.card ≤ 3)
    (hVK : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → col x y ∈ K)
    (hno : ∀ x ∈ insert v V, ∀ y ∈ insert v V, ∀ z ∈ insert v V, x ≠ y → y ≠ z → x ≠ z →
      ¬ (col x y = col y z ∧ col x y = col x z))
    {i : ℕ} (hi : i ∈ K) : (V.filter fun x => col v x = i).card ≤ 5 := by
  by_contra hlt
  push Not at hlt
  have h6 : TriangleRamsey 2 6 := by
    have := triangleRamsey_ramseyBound 2
    rwa [show ramseyBound 2 = 6 by decide] at this
  have hUV : ∀ x ∈ V.filter (fun x => col v x = i), x ∈ V ∧ col v x = i :=
    fun x hx => mem_filter.mp hx
  have hvx : ∀ x ∈ V, v ≠ x := fun x hx h => hv (h ▸ hx)
  have hcolK : ∀ x ∈ V.filter (fun x => col v x = i), ∀ y ∈ V.filter (fun x => col v x = i),
      x < y → col x y ∈ K.erase i := by
    intro x hx y hy hxy
    obtain ⟨hxV, hxi⟩ := hUV x hx
    obtain ⟨hyV, hyi⟩ := hUV y hy
    refine mem_erase.mpr ⟨fun hxyi => ?_, hVK x hxV y hyV hxy.ne⟩
    exact hno v (mem_insert_self v V) x (mem_insert_of_mem hxV) y (mem_insert_of_mem hyV)
      (hvx x hxV) hxy.ne (hvx y hyV) ⟨by rw [hxi, hxyi], by rw [hxi, hyi]⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    h6 _ (K.erase i) col (by rw [card_erase_of_mem hi]; omega) (by omega) hcolK
  exact hno x (mem_insert_of_mem (hUV x hx).1) y (mem_insert_of_mem (hUV y hy).1) z
    (mem_insert_of_mem (hUV z hz).1) hxy.ne hyz.ne (hxy.trans hyz).ne ⟨h1, h2⟩

end ClassicalSchur

namespace ClassicalSchur.Clebsch16

open Finset

/-- Discrete-logarithm mod-3 colour table for `GF(16) = 𝔽₂[x]/(x⁴ + x + 1)` (entry `0` unused). -/
def ggTable : Array ℕ := #[0, 0, 1, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0]

/-- The untwisted Greenwood–Gleason (1955) triangle-free 3-colouring of `K_16` over `GF(16)`
(`20` tricoloured tetrahedra). -/
def clebschU16 (x y : Fin 16) : Fin 3 :=
  if x = y then 0 else Fin.ofNat 3 (ggTable.getD (x.val ^^^ y.val) 0)

/-- Packed 32-bit rows (2 bits per vertex) of Kalbfleisch–Stanton's (1968) twisted triangle-free
3-colouring of `K_16` (`4` tricoloured tetrahedra). -/
def clebschT16Rows : Array ℕ :=
  #[0xaa955000, 0xa1244690, 0x28518a44, 0x48885918, 0x12852468, 0x861211a4,
    0x894a0641, 0x94a80065, 0x25a02911, 0x6240a185, 0x5a028419, 0x14069292,
    0x50291a06, 0x406164a2, 0x015a412a, 0x0514a84a]

/-- Kalbfleisch–Stanton's (1968) twisted triangle-free 3-colouring of `K_16`. -/
def clebschT16 (x y : Fin 16) : Fin 3 :=
  if x = y then 0 else Fin.ofNat 3 (((clebschT16Rows.getD x.val 0) >>> (2 * y.val)) &&& 3)

theorem clebschU16_symm : ∀ x y : Fin 16, clebschU16 x y = clebschU16 y x := by
  decide +kernel

theorem clebschT16_symm : ∀ x y : Fin 16, clebschT16 x y = clebschT16 y x := by
  decide +kernel

/-- A symmetric 3-colouring of the off-diagonal pairs of `Fin n` with no monochromatic triangle. -/
def SymTriangleFree3 (n : ℕ) (g : Fin n → Fin n → Fin 3) : Prop :=
  (∀ x y : Fin n, g x y = g y x) ∧
  ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → ¬ (g x y = g y z ∧ g x y = g x z)

/-- Every vertex in a symmetric triangle-free 3-colouring on `Fin n` has degree at most `5` in
each colour (`R_2(3) = 6`, via `ClassicalSchur.card_nbhd_le_five`). -/
theorem deg3_le_five {n : ℕ} {g : Fin n → Fin n → Fin 3} (hg : SymTriangleFree3 n g)
    (x : Fin n) (c : Fin 3) :
    ((univ : Finset (Fin n)).filter fun y => y ≠ x ∧ g x y = c).card ≤ 5 := by
  let V : Finset ℕ := (range n).erase x.val
  let col : ℕ → ℕ → ℕ := fun a b =>
    if ha : a < n then if hb : b < n then (g ⟨a, ha⟩ ⟨b, hb⟩).val else 0 else 0
  have hcol : ∀ a : Fin n, ∀ b : Fin n, col a.val b.val = (g a b).val := by
    intro a b; simp [col, a.isLt, b.isLt]
  have hsym : ∀ a b, col a b = col b a := by
    intro a b
    by_cases ha : a < n <;> by_cases hb : b < n
    · simp [col, ha, hb, hg.1 ⟨a, ha⟩ ⟨b, hb⟩]
    · simp [col, ha, hb]
    · simp [col, ha, hb]
    · simp [col, ha, hb]
  have hins : insert x.val V = range n := insert_erase (mem_range.mpr x.isLt)
  have h5 := card_nbhd_le_five (V := V) (v := x.val) (notMem_erase x.val _) col hsym
    (K := {0, 1, 2}) (by decide)
    (fun a ha b hb _ => by
      have ha' : a < n := mem_range.mp (mem_of_mem_erase ha)
      have hb' : b < n := mem_range.mp (mem_of_mem_erase hb)
      have hlt : (g ⟨a, ha'⟩ ⟨b, hb'⟩).val < 3 := (g _ _).isLt
      simp only [col, ha', hb', ↓reduceDIte, mem_insert, mem_singleton]
      omega)
    (fun a ha b hb z hz hab hbz haz htri => by
      rw [hins, mem_range] at ha hb hz
      have h1 : g ⟨a, ha⟩ ⟨b, hb⟩ = g ⟨b, hb⟩ ⟨z, hz⟩ :=
        Fin.ext (by simpa [col, ha, hb, hz] using htri.1)
      have h2 : g ⟨a, ha⟩ ⟨b, hb⟩ = g ⟨a, ha⟩ ⟨z, hz⟩ :=
        Fin.ext (by simpa [col, ha, hb, hz] using htri.2)
      exact hg.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨z, hz⟩
        (fun h => hab (congrArg Fin.val h))
        (fun h => hbz (congrArg Fin.val h))
        (fun h => haz (congrArg Fin.val h)) ⟨h1, h2⟩)
    (i := c.val) (by have := c.isLt; simp; omega)
  have hbij : ((univ : Finset (Fin n)).filter fun y => y ≠ x ∧ g x y = c).card =
      (V.filter fun a => col x.val a = c.val).card := by
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_, hne, hgc⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (Fin.ext h), mem_range.mpr y.isLt⟩, ?_⟩
      rw [hcol x y, hgc]
    · intro y1 _ y2 _ h; exact Fin.ext h
    · intro a ha
      obtain ⟨haV, hca⟩ := mem_filter.mp ha
      obtain ⟨hne, har⟩ := mem_erase.mp haV
      have han : a < n := mem_range.mp har
      refine ⟨⟨a, han⟩, mem_filter.mpr ⟨mem_univ _, fun h => hne (congrArg Fin.val h), ?_⟩, rfl⟩
      exact Fin.ext (by simpa [hcol x ⟨a, han⟩] using hca)
  omega

/-- At every vertex `x : Fin n`, the three colour degrees sum to `n − 1`. -/
theorem sum_deg3_eq {n : ℕ} (g : Fin n → Fin n → Fin 3) (x : Fin n) :
    ((univ : Finset (Fin n)).filter fun y => y ≠ x ∧ g x y = 0).card +
    ((univ : Finset (Fin n)).filter fun y => y ≠ x ∧ g x y = 1).card +
    ((univ : Finset (Fin n)).filter fun y => y ≠ x ∧ g x y = 2).card = n - 1 := by
  have hcard := card_eq_sum_card_fiberwise (f := fun y : Fin n => g x y)
    (s := (univ : Finset (Fin n)).erase x) (t := (univ : Finset (Fin 3)))
    (fun _ _ => mem_univ _)
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hcard
  have hfib : ∀ c : Fin 3,
      (((univ : Finset (Fin n)).erase x).filter fun y => g x y = c) =
      ((univ : Finset (Fin n)).filter fun y => y ≠ x ∧ g x y = c) := by
    intro c; ext y; simp [and_comm]
  rw [Fin.sum_univ_three, hfib 0, hfib 1, hfib 2] at hcard
  omega

/-! ### Bitmask domain and decision-tree checker for `n ∈ {15, 16}` -/

/-- Unordered pair index `0 ≤ edgeIdx u v < 120` for `u ≠ v < 16`. -/
def edgeIdx (u v : ℕ) : ℕ :=
  if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v

theorem edgeIdx_comm (u v : ℕ) : edgeIdx u v = edgeIdx v u := by
  unfold edgeIdx
  by_cases h1 : u < v
  · have h2 : ¬ v < u := by omega
    simp [h1, h2]
  · by_cases h2 : v < u
    · simp [h1, h2]
    · have : u = v := by omega
      subst this; rfl

private theorem edgeIdx_lt_120_fin :
    ∀ u v : Fin 16, u ≠ v → edgeIdx u.val v.val < 120 := by
  decide +kernel

theorem edgeIdx_lt_120 {u v : ℕ} (hu : u < 16) (hv : v < 16) (hne : u ≠ v) :
    edgeIdx u v < 120 :=
  edgeIdx_lt_120_fin ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h))

private theorem edgeIdx_eq_iff_fin :
    ∀ u1 v1 u2 v2 : Fin 16, u1 ≠ v1 → u2 ≠ v2 →
      (edgeIdx u1.val v1.val = edgeIdx u2.val v2.val ↔
        (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2)) := by
  decide +kernel

theorem edgeIdx_eq_iff {u1 v1 u2 v2 : ℕ} (hu1 : u1 < 16) (hv1 : v1 < 16)
    (hu2 : u2 < 16) (hv2 : v2 < 16) (hne1 : u1 ≠ v1) (hne2 : u2 ≠ v2) :
    edgeIdx u1 v1 = edgeIdx u2 v2 ↔ (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
  have h := edgeIdx_eq_iff_fin ⟨u1, hu1⟩ ⟨v1, hv1⟩ ⟨u2, hu2⟩ ⟨v2, hv2⟩
    (fun e => hne1 (congrArg Fin.val e)) (fun e => hne2 (congrArg Fin.val e))
  simp only [Fin.ext_iff] at h
  exact h

/-- Three 120-bit masks recording which colours `0, 1, 2` remain allowed on each edge. -/
structure Dom3 where
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ

def Dom3.hasBit (d : Dom3) (u v c : ℕ) : Bool :=
  let idx := edgeIdx u v
  match c with
  | 0 => d.d0.testBit idx
  | 1 => d.d1.testBit idx
  | 2 => d.d2.testBit idx
  | _ => false

theorem Dom3.hasBit_comm (d : Dom3) (u v c : ℕ) : d.hasBit u v c = d.hasBit v u c := by
  simp only [Dom3.hasBit, edgeIdx_comm u v]

def Dom3.isDeadEdge (d : Dom3) (u v : ℕ) : Bool :=
  !d.hasBit u v 0 && !d.hasBit u v 1 && !d.hasBit u v 2

def Dom3.isForced (d : Dom3) (u v c : ℕ) : Bool :=
  match c with
  | 0 => d.hasBit u v 0 && !d.hasBit u v 1 && !d.hasBit u v 2
  | 1 => !d.hasBit u v 0 && d.hasBit u v 1 && !d.hasBit u v 2
  | 2 => !d.hasBit u v 0 && !d.hasBit u v 1 && d.hasBit u v 2
  | _ => false

def clearBit120 (x idx : ℕ) : ℕ :=
  x &&& (((1 <<< 120) - 1) ^^^ (1 <<< idx))

theorem testBit_clearBit120 (x idx j : ℕ) (hj : j < 120) :
    (clearBit120 x idx).testBit j = (x.testBit j && !(idx == j)) := by
  unfold clearBit120
  have h120 : ((1 <<< 120) - 1).testBit j = true := by
    have hm : (1 <<< 120) - 1 = 2 ^ 120 - 1 := by decide
    rw [hm, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hj
  rw [Nat.testBit_and, Nat.testBit_xor, h120, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : idx = j
  · subst h; simp
  · have hb : (idx == j) = false := beq_false_of_ne h
    simp [h, hb]

def Dom3.clearCol (d : Dom3) (u v c : ℕ) : Dom3 :=
  let idx := edgeIdx u v
  match c with
  | 0 => ⟨clearBit120 d.d0 idx, d.d1, d.d2⟩
  | 1 => ⟨d.d0, clearBit120 d.d1 idx, d.d2⟩
  | 2 => ⟨d.d0, d.d1, clearBit120 d.d2 idx⟩
  | _ => d

def Dom3.pin (d : Dom3) (u v c : ℕ) : Dom3 :=
  let idx := edgeIdx u v
  match c with
  | 0 => ⟨d.d0, clearBit120 d.d1 idx, clearBit120 d.d2 idx⟩
  | 1 => ⟨clearBit120 d.d0 idx, d.d1, clearBit120 d.d2 idx⟩
  | 2 => ⟨clearBit120 d.d0 idx, clearBit120 d.d1 idx, d.d2⟩
  | _ => d

def Dom3.all (n : ℕ) : Dom3 :=
  let m := (1 <<< (n * (n - 1) / 2)) - 1
  ⟨m, m, m⟩

/-- Count vertices `y < n` (`y ≠ vx`) whose edge `(vx, y)` is forced to colour `c`. -/
def countForced (n : ℕ) (d : Dom3) (vx c : ℕ) : ℕ :=
  ((Finset.range n).filter fun y => y != vx && d.isForced vx y c).card

/-- Count vertices `y < n` (`y ≠ vx`) whose edge `(vx, y)` still allows colour `c`. -/
def countAllowed (n : ℕ) (d : Dom3) (vx c : ℕ) : ℕ :=
  ((Finset.range n).filter fun y => y != vx && d.hasBit vx y c).card

/-- Triangle star-sweep from a forced colour-`c` edge `(a, b)`. -/
def applyPropStar (n : ℕ) (d : Dom3) (a b c : ℕ) : Dom3 :=
  (List.range n).foldl (fun acc w =>
    if w == a || w == b then acc
    else
      let acc1 := if d.isForced a w c then acc.clearCol b w c else acc
      if d.isForced b w c then acc1.clearCol a w c else acc1) d

/-- Clear colour `c` from all edges `(vx, y)` (`y < n`, `y ≠ vx`) not already forced to `c`. -/
def applyDegClear (n : ℕ) (d : Dom3) (vx c : ℕ) : Dom3 :=
  (List.range n).foldl (fun acc y =>
    if y != vx && !d.isForced vx y c then acc.clearCol vx y c else acc) d

/-- Pin all edges `(vx, y)` (`y < n`, `y ≠ vx`) that still allow colour `c` to colour `c`. -/
def applyDegForce (n : ℕ) (d : Dom3) (vx c : ℕ) : Dom3 :=
  (List.range n).foldl (fun acc y =>
    if y != vx && d.hasBit vx y c then acc.pin vx y c else acc) d

/-- Decision tree for `K_16` classification and `K_15` refutation. -/
inductive KTree where
  | X : KTree
  | Dead (u v : ℕ) : KTree
  | DegOver5 (vx c : ℕ) : KTree
  | DegUnder (vx : ℕ) : KTree
  | PropStar (a b c : ℕ) (next : KTree) : KTree
  | DegClear (vx c : ℕ) (next : KTree) : KTree
  | DegForce (vx c : ℕ) (next : KTree) : KTree
  | Iso (whichU : Bool) (perm : List ℕ) : KTree
  | S (u v : ℕ) (b0 b1 b2 : KTree) : KTree

/-- Check that `perm` is a bijection on `0..15` mapping `d` to `clebschU16` or `clebschT16`. -/
def checkIso16 (d : Dom3) (whichU : Bool) (perm : List ℕ) : Bool :=
  perm.length == 16 &&
  (List.range 16).all (fun i => decide (perm.getD i 0 < 16)) &&
  (List.range 16).all (fun t => perm.contains t) &&
  (List.range 16).all (fun u =>
    (List.range 16).all (fun v =>
      if u < v then
        let pu : Fin 16 := Fin.ofNat 16 (perm.getD u 0)
        let pv : Fin 16 := Fin.ofNat 16 (perm.getD v 0)
        let target := if whichU then clebschU16 pu pv else clebschT16 pu pv
        d.isForced u v target.val
      else true))

/-- Degree-force precondition at vertex `vx` and colour `c < 3`. -/
def degForceCond (n : ℕ) (d : Dom3) (vx c : ℕ) : Bool :=
  let al0 := countAllowed n d vx 0
  let al1 := countAllowed n d vx 1
  let al2 := countAllowed n d vx 2
  if c == 0 then decide (al0 ≤ 5 ∧ al0 + (min 5 al1 + min 5 al2) ≤ n - 1)
  else if c == 1 then decide (al1 ≤ 5 ∧ al1 + (min 5 al0 + min 5 al2) ≤ n - 1)
  else decide (al2 ≤ 5 ∧ al2 + (min 5 al0 + min 5 al1) ≤ n - 1)

/-- Kernel-decidable tree checker for `n ∈ {15, 16}`. -/
def checkKTree (n : ℕ) (d : Dom3) : KTree → Bool
  | .X => false
  | .Dead u v => u < v && v < n && d.isDeadEdge u v
  | .DegOver5 vx c => vx < n && c < 3 && decide (5 < countForced n d vx c)
  | .DegUnder vx =>
    vx < n &&
    decide (min 5 (countAllowed n d vx 0) + min 5 (countAllowed n d vx 1) +
      min 5 (countAllowed n d vx 2) < n - 1)
  | .PropStar a b c next =>
    if a < b && b < n && c < 3 && d.isForced a b c then
      checkKTree n (applyPropStar n d a b c) next
    else false
  | .DegClear vx c next =>
    if vx < n && c < 3 && decide (5 ≤ countForced n d vx c) then
      checkKTree n (applyDegClear n d vx c) next
    else false
  | .DegForce vx c next =>
    if vx < n && c < 3 && degForceCond n d vx c then
      checkKTree n (applyDegForce n d vx c) next
    else false
  | .Iso whichU perm => (n == 16) && checkIso16 d whichU perm
  | .S u v b0 b1 b2 =>
    if u < v && v < n then
      (if d.hasBit u v 0 then checkKTree n (d.pin u v 0) b0 else true) &&
      (if d.hasBit u v 1 then checkKTree n (d.pin u v 1) b1 else true) &&
      (if d.hasBit u v 2 then checkKTree n (d.pin u v 2) b2 else true)
    else false

/-! ### Initial normal-form domains `initDom16` and `initDom15` -/

/-- Normal-form starting domain on `K_16`. -/
def initDom16 : Dom3 :=
  let d := Dom3.all 16
  let d := (List.range 5).foldl (fun acc i => acc.pin 0 (1 + i) 0) d
  let d := (List.range 5).foldl (fun acc i => acc.pin 0 (6 + i) 1) d
  let d := (List.range 5).foldl (fun acc i => acc.pin 0 (11 + i) 2) d
  let d := (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      let u := 1 + i; let v := 1 + j
      if u < v then acc2.pin u v (if v - u == 1 || v - u == 4 then 1 else 2) else acc2) acc) d
  let d := (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      let u := 6 + i; let v := 6 + j
      if u < v then acc2.pin u v (if v - u == 1 || v - u == 4 then 0 else 2) else acc2) acc) d
  let d := (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      let u := 11 + i; let v := 11 + j
      if u < v then acc2.pin u v (if v - u == 1 || v - u == 4 then 0 else 1) else acc2) acc) d
  let d := (List.range 5).foldl (fun acc i =>
    let v := 6 + i
    if v == 6 || v == 8 then acc.pin 1 v 0 else acc.clearCol 1 v 0) d
  (List.range 5).foldl (fun acc i =>
    let v := 11 + i
    if v == 11 || v == 13 then acc.pin 1 v 0 else acc.clearCol 1 v 0) d

/-- Normal-form starting domain on `K_15` for `no_mono_deficient_edge_15`. -/
def initDom15 : Dom3 :=
  let d := Dom3.all 15
  let d := (List.range 4).foldl (fun acc i => acc.pin 0 (1 + i) 0) d
  let d := (List.range 5).foldl (fun acc i => acc.pin 0 (5 + i) 1) d
  let d := (List.range 5).foldl (fun acc i => acc.pin 0 (10 + i) 2) d
  let d := (List.range 4).foldl (fun acc i =>
    (List.range 4).foldl (fun acc2 j =>
      let u := 1 + i; let v := 1 + j
      if u < v then acc2.clearCol u v 0 else acc2) acc) d
  let d := (d.pin 2 3 1).pin 2 4 2
  let d := (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      let u := 5 + i; let v := 5 + j
      if u < v then acc2.pin u v (if v - u == 1 || v - u == 4 then 0 else 2) else acc2) acc) d
  let d := (List.range 5).foldl (fun acc i =>
    (List.range 5).foldl (fun acc2 j =>
      let u := 10 + i; let v := 10 + j
      if u < v then acc2.pin u v (if v - u == 1 || v - u == 4 then 0 else 1) else acc2) acc) d
  (List.range 15).foldl (fun acc v =>
    if v == 1 then acc
    else if v == 0 || v == 5 || v == 7 || v == 10 then acc.pin 1 v 0
    else acc.clearCol 1 v 0) d

/-! ### Soundness of `checkKTree` -/

/-- `g` satisfies the bitmask domain `d` on all off-diagonal pairs of `Fin n`. -/
def SatisfiesDom (n : ℕ) (d : Dom3) (g : Fin n → Fin n → Fin 3) : Prop :=
  ∀ x y : Fin n, x ≠ y → d.hasBit x.val y.val (g x y).val = true

/-- Conclusion established by `checkKTree n d t = true`: at `n = 16`, `g` is vertex-isomorphic to
`clebschT16` or `clebschU16`; at any `n ≠ 16` (in particular `n = 15`), `False`. -/
def KTreeConclusion : (n : ℕ) → (Fin n → Fin n → Fin 3) → Prop
  | 16, g => ∃ σ : Equiv.Perm (Fin 16),
      (∀ x y : Fin 16, x ≠ y → g x y = clebschT16 (σ x) (σ y)) ∨
      (∀ x y : Fin 16, x ≠ y → g x y = clebschU16 (σ x) (σ y))
  | _, _ => False

private theorem hasBit_clearCol_other {d : Dom3} {u v c : ℕ} {n : ℕ} (hn : n ≤ 16)
    (hu : u < n) (hv : v < n) (hne : u ≠ v)
    {x y : Fin n} (hxy : x ≠ y) {q : Fin 3}
    (hdiff : ¬ ((x.val = u ∧ y.val = v ∨ x.val = v ∧ y.val = u) ∧ q.val = c)) :
    (d.clearCol u v c).hasBit x.val y.val q.val = d.hasBit x.val y.val q.val := by
  have hj : edgeIdx x.val y.val < 120 :=
    edgeIdx_lt_120 (lt_of_lt_of_le x.isLt hn) (lt_of_lt_of_le y.isLt hn)
      (fun h => hxy (Fin.ext h))
  by_cases hqc : q.val = c
  · subst hqc
    have hidx_ne : edgeIdx u v ≠ edgeIdx x.val y.val := by
      intro heq
      have hpair := (edgeIdx_eq_iff (lt_of_lt_of_le hu hn) (lt_of_lt_of_le hv hn)
        (lt_of_lt_of_le x.isLt hn) (lt_of_lt_of_le y.isLt hn) hne
        (fun h => hxy (Fin.ext h))).mp heq
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hdiff ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact hdiff ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
    fin_cases q <;>
      simp [Dom3.clearCol, Dom3.hasBit, testBit_clearBit120 _ _ _ hj, beq_false_of_ne hidx_ne]
  · rcases c with _ | _ | _ | _ <;> fin_cases q <;>
      simp_all [Dom3.clearCol, Dom3.hasBit]

private theorem hasBit_pin_of_eq {d : Dom3} {u v : ℕ} {n : ℕ} (hn : n ≤ 16)
    (hu : u < n) (hv : v < n) (hne : u ≠ v) (c : Fin 3)
    {g : Fin n → Fin n → Fin 3} (hsym : ∀ a b, g a b = g b a)
    (hguv : g ⟨u, hu⟩ ⟨v, hv⟩ = c) (hsat : SatisfiesDom n d g) :
    SatisfiesDom n (d.pin u v c.val) g := by
  intro x y hxy
  have hbase := hsat x y hxy
  by_cases hpair : (x.val = u ∧ y.val = v) ∨ (x.val = v ∧ y.val = u)
  · have hgx : g x y = c := by
      rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have ex : x = ⟨u, hu⟩ := Fin.ext hx
        have ey : y = ⟨v, hv⟩ := Fin.ext hy
        rw [ex, ey, hguv]
      · have ex : x = ⟨v, hv⟩ := Fin.ext hx
        have ey : y = ⟨u, hu⟩ := Fin.ext hy
        rw [ex, ey, hsym, hguv]
    rw [hgx] at hbase ⊢
    fin_cases c <;> exact hbase
  · have hj : edgeIdx x.val y.val < 120 :=
      edgeIdx_lt_120 (lt_of_lt_of_le x.isLt hn) (lt_of_lt_of_le y.isLt hn)
        (fun h => hxy (Fin.ext h))
    have hidx_ne : edgeIdx u v ≠ edgeIdx x.val y.val := by
      intro heq
      have hp := (edgeIdx_eq_iff (lt_of_lt_of_le hu hn) (lt_of_lt_of_le hv hn)
        (lt_of_lt_of_le x.isLt hn) (lt_of_lt_of_le y.isLt hn) hne
        (fun h => hxy (Fin.ext h))).mp heq
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hpair (Or.inl ⟨rfl, rfl⟩)
      · exact hpair (Or.inr ⟨rfl, rfl⟩)
    generalize g x y = q at hbase ⊢
    fin_cases c <;> fin_cases q <;>
      simp_all [Dom3.pin, Dom3.hasBit, testBit_clearBit120 _ _ _ hj, beq_false_of_ne hidx_ne]

private theorem eq_of_isForced {n : ℕ} {d : Dom3} {g : Fin n → Fin n → Fin 3}
    (hsat : SatisfiesDom n d g) {u v c : ℕ} (hu : u < n) (hv : v < n) (hc : c < 3)
    (hne : u ≠ v) (hf : d.isForced u v c = true) :
    g ⟨u, hu⟩ ⟨v, hv⟩ = ⟨c, hc⟩ := by
  have hbit := hsat ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Fin.val h))
  apply Fin.ext
  generalize hg : g ⟨u, hu⟩ ⟨v, hv⟩ = q at hbit ⊢
  interval_cases c <;> fin_cases q <;> simp_all [Dom3.isForced]

private theorem countForced_eq_card {n : ℕ} (d : Dom3) {vx : ℕ} (hvx : vx < n) (c : ℕ) :
    countForced n d vx c =
      ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ d.isForced vx y.val c = true).card := by
  unfold countForced
  refine card_bij (fun y hy => ⟨y, mem_range.mp (mem_filter.mp hy).1⟩) ?_ ?_ ?_
  · intro y hy
    obtain ⟨_, hcond⟩ := mem_filter.mp hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    exact mem_filter.mpr ⟨mem_univ _, fun e => hcond.1 (congrArg Fin.val e), hcond.2⟩
  · intro y1 _ y2 _ e; exact congrArg Fin.val e
  · intro y hy
    obtain ⟨_, hne, hf⟩ := mem_filter.mp hy
    refine ⟨y.val, mem_filter.mpr ⟨mem_range.mpr y.isLt, ?_⟩, Fin.eta y y.isLt⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨fun e => hne (Fin.ext e), hf⟩

private theorem countAllowed_eq_card {n : ℕ} (d : Dom3) {vx : ℕ} (hvx : vx < n) (c : ℕ) :
    countAllowed n d vx c =
      ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ d.hasBit vx y.val c = true).card := by
  unfold countAllowed
  refine card_bij (fun y hy => ⟨y, mem_range.mp (mem_filter.mp hy).1⟩) ?_ ?_ ?_
  · intro y hy
    obtain ⟨_, hcond⟩ := mem_filter.mp hy
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
    exact mem_filter.mpr ⟨mem_univ _, fun e => hcond.1 (congrArg Fin.val e), hcond.2⟩
  · intro y1 _ y2 _ e; exact congrArg Fin.val e
  · intro y hy
    obtain ⟨_, hne, hb⟩ := mem_filter.mp hy
    refine ⟨y.val, mem_filter.mpr ⟨mem_range.mpr y.isLt, ?_⟩, Fin.eta y y.isLt⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨fun e => hne (Fin.ext e), hb⟩

private theorem countForced_le_deg {n : ℕ} {d : Dom3} {g : Fin n → Fin n → Fin 3}
    (hsat : SatisfiesDom n d g) {vx c : ℕ} (hvx : vx < n) (hc : c < 3) :
    countForced n d vx c ≤
      ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = ⟨c, hc⟩).card := by
  rw [countForced_eq_card d hvx c]
  refine card_le_card fun y hy => ?_
  obtain ⟨_, hne, hf⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_univ _, hne,
    eq_of_isForced hsat hvx y.isLt hc (fun e => hne (Fin.ext e.symm)) hf⟩

private theorem deg_le_countAllowed {n : ℕ} {d : Dom3} {g : Fin n → Fin n → Fin 3}
    (hsat : SatisfiesDom n d g) {vx : ℕ} (hvx : vx < n) (c : Fin 3) :
    ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = c).card ≤
      countAllowed n d vx c.val := by
  rw [countAllowed_eq_card d hvx c.val]
  refine card_le_card fun y hy => ?_
  obtain ⟨_, hne, hgy⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
  rw [← hgy]
  exact hsat ⟨vx, hvx⟩ y (fun e => hne e.symm)

/-- Soundness of `checkKTree` for `n ≤ 16`: if `g` is a symmetric triangle-free 3-colouring of
`Fin n` satisfying `d` and `checkKTree n d t = true`, then `KTreeConclusion n g` holds. -/
theorem checkKTree_sound {n : ℕ} (hn : n ≤ 16) {g : Fin n → Fin n → Fin 3}
    (hg : SymTriangleFree3 n g) :
    ∀ (t : KTree) (d : Dom3), checkKTree n d t = true → SatisfiesDom n d g →
      KTreeConclusion n g := by
  intro t
  induction t with
  | X => intro d h _; simp [checkKTree] at h
  | Dead u v =>
    intro d h hsat
    simp only [checkKTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨huv, hvn⟩, hdead⟩ := h
    have hun : u < n := lt_trans huv hvn
    have hb := hsat ⟨u, hun⟩ ⟨v, hvn⟩ (fun e => (ne_of_lt huv) (congrArg Fin.val e))
    simp only [Dom3.isDeadEdge, Bool.and_eq_true, Bool.not_eq_true'] at hdead
    generalize g ⟨u, hun⟩ ⟨v, hvn⟩ = q at hb
    fin_cases q <;> simp_all [Dom3.hasBit]
  | DegOver5 vx c =>
    intro d h hsat
    simp only [checkKTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hvx, hc⟩, h5⟩ := h
    have hle := countForced_le_deg hsat hvx hc
    have hcap := deg3_le_five hg ⟨vx, hvx⟩ ⟨c, hc⟩
    omega
  | DegUnder vx =>
    intro d h hsat
    simp only [checkKTree, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hvx, hsumlt⟩ := h
    have hd0 := deg3_le_five hg ⟨vx, hvx⟩ 0
    have hd1 := deg3_le_five hg ⟨vx, hvx⟩ 1
    have hd2 := deg3_le_five hg ⟨vx, hvx⟩ 2
    have ha0 := deg_le_countAllowed hsat hvx 0
    have ha1 := deg_le_countAllowed hsat hvx 1
    have ha2 := deg_le_countAllowed hsat hvx 2
    simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl] at ha0 ha1 ha2
    have htot := sum_deg3_eq g ⟨vx, hvx⟩
    omega
  | PropStar a b c next ih =>
    intro d h hsat
    simp only [checkKTree] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hab, hbn⟩, hc⟩, hfab⟩ := hcond
      have han : a < n := lt_trans hab hbn
      have hgab : g ⟨a, han⟩ ⟨b, hbn⟩ = ⟨c, hc⟩ :=
        eq_of_isForced hsat han hbn hc (ne_of_lt hab) hfab
      apply ih (applyPropStar n d a b c) h
      suffices hfold : ∀ (ws : List ℕ) (acc : Dom3),
          (∀ w ∈ ws, w < n) → SatisfiesDom n acc g →
          SatisfiesDom n (ws.foldl (fun acc w =>
            if w == a || w == b then acc
            else
              let acc1 := if d.isForced a w c then acc.clearCol b w c else acc
              if d.isForced b w c then acc1.clearCol a w c else acc1) acc) g by
        exact hfold (List.range n) d (fun w hw => List.mem_range.mp hw) hsat
      intro ws
      induction ws with
      | nil => intro acc _ hacc; exact hacc
      | cons w ws ihw =>
        intro acc hws hacc
        simp only [List.foldl_cons]
        apply ihw _ (fun z hz => hws z (List.mem_cons_of_mem _ hz))
        have hwn : w < n := hws w (List.mem_cons_self ..)
        by_cases hwab : (w == a || w == b) = true
        · simp [hwab, hacc]
        · simp only [hwab, Bool.false_eq_true, ↓reduceIte]
          have hwa : w ≠ a := by intro e; subst e; simp at hwab
          have hwb : w ≠ b := by intro e; subst e; simp at hwab
          have hstep1 : SatisfiesDom n
              (if d.isForced a w c then acc.clearCol b w c else acc) g := by
            by_cases hf1 : d.isForced a w c = true
            · simp only [hf1, ↓reduceIte]
              have hgaw : g ⟨a, han⟩ ⟨w, hwn⟩ = ⟨c, hc⟩ :=
                eq_of_isForced hsat han hwn hc hwa.symm hf1
              intro x y hxy
              rw [hasBit_clearCol_other hn hbn hwn hwb.symm hxy]
              · exact hacc x y hxy
              · rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hqc⟩
                · have ex : x = ⟨b, hbn⟩ := Fin.ext hx
                  have ey : y = ⟨w, hwn⟩ := Fin.ext hy
                  have hgbw : g ⟨b, hbn⟩ ⟨w, hwn⟩ = ⟨c, hc⟩ := Fin.ext (by rw [← ex, ← ey, hqc])
                  exact hg.2 ⟨a, han⟩ ⟨b, hbn⟩ ⟨w, hwn⟩ (ne_of_lt hab)
                    (fun e => hwb (congrArg Fin.val e).symm)
                    (fun e => hwa (congrArg Fin.val e).symm)
                    ⟨hgab.trans hgbw.symm, hgab.trans hgaw.symm⟩
                · have ex : x = ⟨w, hwn⟩ := Fin.ext hx
                  have ey : y = ⟨b, hbn⟩ := Fin.ext hy
                  have hgbw : g ⟨b, hbn⟩ ⟨w, hwn⟩ = ⟨c, hc⟩ := by
                    rw [hg.1]; exact Fin.ext (by rw [← ex, ← ey, hqc])
                  exact hg.2 ⟨a, han⟩ ⟨b, hbn⟩ ⟨w, hwn⟩ (ne_of_lt hab)
                    (fun e => hwb (congrArg Fin.val e).symm)
                    (fun e => hwa (congrArg Fin.val e).symm)
                    ⟨hgab.trans hgbw.symm, hgab.trans hgaw.symm⟩
            · simp [hf1, hacc]
          by_cases hf2 : d.isForced b w c = true
          · simp only [hf2, ↓reduceIte]
            have hgbw : g ⟨b, hbn⟩ ⟨w, hwn⟩ = ⟨c, hc⟩ :=
              eq_of_isForced hsat hbn hwn hc hwb.symm hf2
            intro x y hxy
            rw [hasBit_clearCol_other hn han hwn hwa.symm hxy]
            · exact hstep1 x y hxy
            · rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hqc⟩
              · have ex : x = ⟨a, han⟩ := Fin.ext hx
                have ey : y = ⟨w, hwn⟩ := Fin.ext hy
                have hgaw : g ⟨a, han⟩ ⟨w, hwn⟩ = ⟨c, hc⟩ := Fin.ext (by rw [← ex, ← ey, hqc])
                exact hg.2 ⟨a, han⟩ ⟨b, hbn⟩ ⟨w, hwn⟩ (ne_of_lt hab)
                  (fun e => hwb (congrArg Fin.val e).symm)
                  (fun e => hwa (congrArg Fin.val e).symm)
                  ⟨hgab.trans hgbw.symm, hgab.trans hgaw.symm⟩
              · have ex : x = ⟨w, hwn⟩ := Fin.ext hx
                have ey : y = ⟨a, han⟩ := Fin.ext hy
                have hgaw : g ⟨a, han⟩ ⟨w, hwn⟩ = ⟨c, hc⟩ := by
                  rw [hg.1]; exact Fin.ext (by rw [← ex, ← ey, hqc])
                exact hg.2 ⟨a, han⟩ ⟨b, hbn⟩ ⟨w, hwn⟩ (ne_of_lt hab)
                  (fun e => hwb (congrArg Fin.val e).symm)
                  (fun e => hwa (congrArg Fin.val e).symm)
                  ⟨hgab.trans hgbw.symm, hgab.trans hgaw.symm⟩
          · simp [hf2, hstep1]
    · simp at h
  | DegClear vx c next ih =>
    intro d h hsat
    simp only [checkKTree] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hvx, hc⟩, hfc5⟩ := hcond
      apply ih (applyDegClear n d vx c) h
      have hF_card := countForced_eq_card d hvx c
      have hFD_sub :
          ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ d.isForced vx y.val c = true) ⊆
          ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = ⟨c, hc⟩) := by
        intro y hy
        obtain ⟨_, hne, hf⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_univ _, hne,
          eq_of_isForced hsat hvx y.isLt hc (fun e => hne (Fin.ext e.symm)) hf⟩
      have hD_le5 := deg3_le_five hg ⟨vx, hvx⟩ ⟨c, hc⟩
      have hFD_eq := eq_of_subset_of_card_le hFD_sub (by omega)
      suffices hfold : ∀ (ys : List ℕ) (acc : Dom3),
          (∀ y ∈ ys, y < n) → SatisfiesDom n acc g →
          SatisfiesDom n (ys.foldl (fun acc y =>
            if y != vx && !d.isForced vx y c then acc.clearCol vx y c else acc) acc) g by
        exact hfold (List.range n) d (fun y hy => List.mem_range.mp hy) hsat
      intro ys
      induction ys with
      | nil => intro acc _ hacc; exact hacc
      | cons y ys ihy =>
        intro acc hys hacc
        simp only [List.foldl_cons]
        apply ihy _ (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        have hyn : y < n := hys y (List.mem_cons_self ..)
        by_cases hcondy : (y != vx && !d.isForced vx y c) = true
        · simp only [hcondy, ↓reduceIte]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcondy
          intro a b hab
          rw [hasBit_clearCol_other hn hvx hyn (Ne.symm hcondy.1) hab]
          · exact hacc a b hab
          · rintro ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, hqc⟩
            · have ea : a = ⟨vx, hvx⟩ := Fin.ext ha
              have eb : b = ⟨y, hyn⟩ := Fin.ext hb
              have hmem : (⟨y, hyn⟩ : Fin n) ∈
                  (univ : Finset (Fin n)).filter
                    fun z => z ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ z = ⟨c, hc⟩ :=
                mem_filter.mpr ⟨mem_univ _, fun e => hcondy.1 (congrArg Fin.val e),
                  Fin.ext (by rw [← ea, ← eb, hqc])⟩
              rw [← hFD_eq] at hmem
              have := (mem_filter.mp hmem).2.2
              rw [hcondy.2] at this; exact Bool.false_ne_true this
            · have ea : a = ⟨y, hyn⟩ := Fin.ext ha
              have eb : b = ⟨vx, hvx⟩ := Fin.ext hb
              have hmem : (⟨y, hyn⟩ : Fin n) ∈
                  (univ : Finset (Fin n)).filter
                    fun z => z ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ z = ⟨c, hc⟩ :=
                mem_filter.mpr ⟨mem_univ _, fun e => hcondy.1 (congrArg Fin.val e),
                  by rw [hg.1]; exact Fin.ext (by rw [← ea, ← eb, hqc])⟩
              rw [← hFD_eq] at hmem
              have := (mem_filter.mp hmem).2.2
              rw [hcondy.2] at this; exact Bool.false_ne_true this
        · simp [hcondy, hacc]
    · simp at h
  | DegForce vx c next ih =>
    intro d h hsat
    simp only [checkKTree] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hvx, hc⟩, hdf⟩ := hcond
      apply ih (applyDegForce n d vx c) h
      have hd0 := deg3_le_five hg ⟨vx, hvx⟩ 0
      have hd1 := deg3_le_five hg ⟨vx, hvx⟩ 1
      have hd2 := deg3_le_five hg ⟨vx, hvx⟩ 2
      have ha0 := deg_le_countAllowed hsat hvx 0
      have ha1 := deg_le_countAllowed hsat hvx 1
      have ha2 := deg_le_countAllowed hsat hvx 2
      simp only [Fin.val_zero, Fin.val_one, show (2 : Fin 3).val = 2 from rfl] at ha0 ha1 ha2
      have htot := sum_deg3_eq g ⟨vx, hvx⟩
      have hdeg_eq : ((univ : Finset (Fin n)).filter
          fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = ⟨c, hc⟩).card = countAllowed n d vx c := by
        unfold degForceCond at hdf
        interval_cases c
        · simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hdf
          change ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = 0).card =
            countAllowed n d vx 0
          omega
        · simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
            beq_self_eq_true, decide_eq_true_eq] at hdf
          change ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = 1).card =
            countAllowed n d vx 1
          omega
        · simp only [show (2 == 0) = false by decide, show (2 == 1) = false by decide,
            Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hdf
          change ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = 2).card =
            countAllowed n d vx 2
          omega
      have hA_card := countAllowed_eq_card d hvx c
      have hDA_sub :
          ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ g ⟨vx, hvx⟩ y = ⟨c, hc⟩) ⊆
          ((univ : Finset (Fin n)).filter fun y => y ≠ ⟨vx, hvx⟩ ∧ d.hasBit vx y.val c = true) := by
        intro y hy
        obtain ⟨_, hne, hgy⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
        have := hsat ⟨vx, hvx⟩ y (fun e => hne e.symm)
        rwa [hgy] at this
      have hDA_eq := eq_of_subset_of_card_le hDA_sub (by omega)
      suffices hfold : ∀ (ys : List ℕ) (acc : Dom3),
          (∀ y ∈ ys, y < n) → SatisfiesDom n acc g →
          SatisfiesDom n (ys.foldl (fun acc y =>
            if y != vx && d.hasBit vx y c then acc.pin vx y c else acc) acc) g by
        exact hfold (List.range n) d (fun y hy => List.mem_range.mp hy) hsat
      intro ys
      induction ys with
      | nil => intro acc _ hacc; exact hacc
      | cons y ys ihy =>
        intro acc hys hacc
        simp only [List.foldl_cons]
        apply ihy _ (fun z hz => hys z (List.mem_cons_of_mem _ hz))
        have hyn : y < n := hys y (List.mem_cons_self ..)
        by_cases hcy : (y != vx && d.hasBit vx y c) = true
        · simp only [hcy, ↓reduceIte]
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcy
          have hmem : (⟨y, hyn⟩ : Fin n) ∈
              (univ : Finset (Fin n)).filter
                fun z => z ≠ ⟨vx, hvx⟩ ∧ d.hasBit vx z.val c = true :=
            mem_filter.mpr ⟨mem_univ _, fun e => hcy.1 (congrArg Fin.val e), hcy.2⟩
          rw [← hDA_eq] at hmem
          have hgy : g ⟨vx, hvx⟩ ⟨y, hyn⟩ = ⟨c, hc⟩ := (mem_filter.mp hmem).2.2
          exact hasBit_pin_of_eq hn hvx hyn (Ne.symm hcy.1) ⟨c, hc⟩ hg.1 hgy hacc
        · simp [hcy, hacc]
    · simp at h
  | Iso whichU perm =>
    intro d h hsat
    simp only [checkKTree, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hiso⟩ := h
    simp only [checkIso16, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hiso
    obtain ⟨⟨⟨hlen, hlt16⟩, hcov⟩, hpairs⟩ := hiso
    let f : Fin 16 → Fin 16 := fun x => Fin.ofNat 16 (perm.getD x.val 0)
    have hf_val : ∀ x : Fin 16, (f x).val = perm.getD x.val 0 := fun x =>
      Nat.mod_eq_of_lt (hlt16 x.val x.isLt)
    have hsurj : Function.Surjective f := by
      intro t
      have ht := hcov t.val t.isLt
      rw [List.contains_iff_mem] at ht
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem ht
      refine ⟨⟨idx, by omega⟩, Fin.ext ?_⟩
      rw [hf_val, List.getD_eq_getElem _ _ hidx, hval]
    have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩
    let σ : Equiv.Perm (Fin 16) := Equiv.ofBijective f hbij
    have hσ : ∀ x : Fin 16, σ x = f x := fun _ => rfl
    refine ⟨σ, ?_⟩
    have hedge : ∀ x y : Fin 16, x ≠ y →
        g x y = (if whichU then clebschU16 (σ x) (σ y) else clebschT16 (σ x) (σ y)) := by
      intro x y hxy
      rcases lt_or_gt_of_ne (fun e => hxy (Fin.ext e)) with hlt | hgt
      · have hp := hpairs x.val x.isLt y.val y.isLt
        simp only [hlt, ↓reduceIte] at hp
        rw [hσ, hσ]
        exact eq_of_isForced hsat x.isLt y.isLt (Fin.isLt _) (ne_of_lt hlt) hp
      · have hp := hpairs y.val y.isLt x.val x.isLt
        simp only [hgt, ↓reduceIte] at hp
        have hyx := eq_of_isForced hsat y.isLt x.isLt (Fin.isLt _) (ne_of_lt hgt) hp
        rw [hg.1 x y, hyx, hσ, hσ]
        cases whichU
        · dsimp only [Bool.false_eq_true, ↓reduceIte, f]
          exact clebschT16_symm _ _
        · dsimp only [↓reduceIte, f]
          exact clebschU16_symm _ _
    cases whichU
    · exact Or.inl fun x y hxy => by simpa using hedge x y hxy
    · exact Or.inr fun x y hxy => by simpa using hedge x y hxy
  | S u v b0 b1 b2 ih0 ih1 ih2 =>
    intro d h hsat
    simp only [checkKTree] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨huv, hvn⟩ := hcond
      have hun : u < n := lt_trans huv hvn
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have hbit := hsat ⟨u, hun⟩ ⟨v, hvn⟩ (fun e => (ne_of_lt huv) (congrArg Fin.val e))
      have hguv : g ⟨u, hun⟩ ⟨v, hvn⟩ = 0 ∨ g ⟨u, hun⟩ ⟨v, hvn⟩ = 1 ∨ g ⟨u, hun⟩ ⟨v, hvn⟩ = 2 := by
        generalize g ⟨u, hun⟩ ⟨v, hvn⟩ = q; fin_cases q <;> simp
      rcases hguv with hc | hc | hc
      · rw [hc] at hbit; change d.hasBit u v 0 = true at hbit
        rw [hbit] at h0; simp only [↓reduceIte] at h0
        exact ih0 _ h0 (hasBit_pin_of_eq hn hun hvn (ne_of_lt huv) 0 hg.1 hc hsat)
      · rw [hc] at hbit; change d.hasBit u v 1 = true at hbit
        rw [hbit] at h1; simp only [↓reduceIte] at h1
        exact ih1 _ h1 (hasBit_pin_of_eq hn hun hvn (ne_of_lt huv) 1 hg.1 hc hsat)
      · rw [hc] at hbit; change d.hasBit u v 2 = true at hbit
        rw [hbit] at h2; simp only [↓reduceIte] at h2
        exact ih2 _ h2 (hasBit_pin_of_eq hn hun hvn (ne_of_lt huv) 2 hg.1 hc hsat)
    · simp at h

end ClassicalSchur.Clebsch16
