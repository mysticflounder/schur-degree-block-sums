/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

@[expose] public section

/-!
# The kernel-evaluated checker of `R_4(3) ≤ 62`, in core Lean

The definitions that the `decide +kernel` certificates of `ClassicalSchur.TriangleRamseyFour62`
evaluate: the register-backed vectors `Vec4`, `Vec16` and `Vec32`, the bitmask operations, the
Clebsch embedding oracle `canEmbed16`, the template colouring `tmplCol`, the domain `Dom4`, the
tree `HTree` and its verifier `checkHTree`, the model description `ModelSpec`, the initial domain
`initModelDom` and the model-list verifier `checkModelList`. It also proves the equations that
the certificate modules use to combine their checks (`withDom4_eq`, `initModelDomStrict_eq`,
`checkModelList_exists_append`).

This module imports only core Lean, so a certificate module that imports it loads a small
environment. The soundness theorems `checkHTree_sound` and `checkModelList_sound`, and the
completeness theorem `canEmbed16_complete`, are in `ClassicalSchur.TriangleRamseyFour62.Base`.
-/

/-- The natural numbers; the same notation as Mathlib's, local to this core-only module. -/
local notation "ℕ" => Nat

namespace ClassicalSchur.TriangleRamseyFour62

/-! ### Constant-depth O(1) vectors -/

/-- A four-entry vector stored as a flat structure, so that kernel evaluation reads or writes an
entry at constant depth. -/
structure Vec4 (α : Type _) where
  /-- Entry `0`. -/
  a0 : α
  /-- Entry `1`. -/
  a1 : α
  /-- Entry `2`. -/
  a2 : α
  /-- Entry `3`. -/
  a3 : α
  deriving DecidableEq

namespace Vec4

/-- The vector with all four entries equal to `x`. -/
@[inline] def replicate (x : α) : Vec4 α := ⟨x, x, x, x⟩

/-- Entry `i` of `v`; every index `i ≥ 3` reads entry `3`. -/
@[inline] def get (v : Vec4 α) (i : ℕ) : α :=
  match i with
  | 0 => v.a0
  | 1 => v.a1
  | 2 => v.a2
  | _ => v.a3

/-- `v` with entry `i` replaced by `x`; every index `i ≥ 3` writes entry `3`. -/
@[inline] def set (v : Vec4 α) (i : ℕ) (x : α) : Vec4 α :=
  match v with
  | ⟨a0, a1, a2, a3⟩ =>
    match i with
    | 0 => ⟨x, a1, a2, a3⟩
    | 1 => ⟨a0, x, a2, a3⟩
    | 2 => ⟨a0, a1, x, a3⟩
    | _ => ⟨a0, a1, a2, x⟩

end Vec4

/-- A sixteen-entry vector stored as four `Vec4` blocks: entry `i` is slot `i % 4` of block
`i / 4`. -/
structure Vec16 (α : Type _) where
  /-- The four blocks of four entries. -/
  b : Vec4 (Vec4 α)
  deriving DecidableEq

namespace Vec16

/-- The vector with all sixteen entries equal to `x`. -/
@[inline] def replicate (x : α) : Vec16 α := ⟨Vec4.replicate (Vec4.replicate x)⟩

/-- Entry `i` of `v` for `i < 16`, read as slot `i % 4` of block `i / 4`. -/
@[inline] def get (v : Vec16 α) (i : ℕ) : α :=
  (v.b.get (i / 4)).get (i % 4)

/-- `v` with entry `i < 16` replaced by `x`. -/
@[inline] def set (v : Vec16 α) (i : ℕ) (x : α) : Vec16 α :=
  match v with
  | ⟨b⟩ => ⟨b.set (i / 4) ((b.get (i / 4)).set (i % 4) x)⟩

/-- The vector with entries `f 0, …, f 15`. -/
def ofFn (f : Fin 16 → α) : Vec16 α :=
  ⟨⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩,
    ⟨f 8, f 9, f 10, f 11⟩, ⟨f 12, f 13, f 14, f 15⟩⟩⟩

end Vec16

/-- A thirty-two-entry vector stored as two `Vec16` halves. -/
structure Vec32 (α : Type _) where
  /-- Entries `0` to `15`. -/
  lo : Vec16 α
  /-- Entries `16` to `31`. -/
  hi : Vec16 α

namespace Vec32

/-- The vector with all thirty-two entries equal to `x`. -/
@[inline] def replicate (x : α) : Vec32 α := ⟨Vec16.replicate x, Vec16.replicate x⟩

/-- Entry `i` of `v`: entry `i` of `lo` when `i ≤ 15`, else entry `i - 16` of `hi`. -/
@[inline] def get (v : Vec32 α) (i : ℕ) : α :=
  if Nat.ble i 15 then v.lo.get i else v.hi.get (i - 16)

/-- `v` with entry `i` replaced by `x`: in `lo` when `i ≤ 15`, else at `i - 16` in `hi`. -/
@[inline] def set (v : Vec32 α) (i : ℕ) (x : α) : Vec32 α :=
  match v with
  | ⟨lo, hi⟩ => if Nat.ble i 15 then ⟨lo.set i x, hi⟩ else ⟨lo, hi.set (i - 16) x⟩

end Vec32

/-- `withNat n k` is `k n` (`withNat_eq`). It matches on `n` before calling `k`, so kernel
evaluation reduces `n` to a numeral once instead of passing the unevaluated term into `k`. -/
def withNat {α : Type _} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ p => k (Nat.add p 1)

/-- `withNat n k` is `k n`. -/
theorem withNat_eq {α : Type _} (n : ℕ) (k : ℕ → α) : withNat n k = k n := by
  cases n <;> rfl

/-- `withVec4 v k` is `k v` (`withVec4_eq`); each entry of `v` is first evaluated with `withNat`. -/
def withVec4 {α : Type _} (v : Vec4 ℕ) (k : Vec4 ℕ → α) : α :=
  withNat v.a0 fun a0 =>
  withNat v.a1 fun a1 =>
  withNat v.a2 fun a2 =>
  withNat v.a3 fun a3 =>
  k ⟨a0, a1, a2, a3⟩

/-- `withVec4 v k` is `k v`. -/
theorem withVec4_eq {α : Type _} (v : Vec4 ℕ) (k : Vec4 ℕ → α) : withVec4 v k = k v := by
  cases v; simp only [withVec4, withNat_eq]

/-- `withVec16 v k` is `k v` (`withVec16_eq`); each block of `v` is first evaluated with
`withVec4`. -/
def withVec16 {α : Type _} (v : Vec16 ℕ) (k : Vec16 ℕ → α) : α :=
  withVec4 v.b.a0 fun r0 =>
  withVec4 v.b.a1 fun r1 =>
  withVec4 v.b.a2 fun r2 =>
  withVec4 v.b.a3 fun r3 =>
  k ⟨⟨r0, r1, r2, r3⟩⟩

/-- `withVec16 v k` is `k v`. -/
theorem withVec16_eq {α : Type _} (v : Vec16 ℕ) (k : Vec16 ℕ → α) : withVec16 v k = k v := by
  rcases v with ⟨⟨r0, r1, r2, r3⟩⟩
  simp only [withVec16, withVec4_eq]

/-- `withVec32 v k` is `k v` (`withVec32_eq`); both halves of `v` are first evaluated with
`withVec16`. -/
def withVec32 {α : Type _} (v : Vec32 ℕ) (k : Vec32 ℕ → α) : α :=
  withVec16 v.lo fun lo =>
  withVec16 v.hi fun hi =>
  k ⟨lo, hi⟩

/-- `withVec32 v k` is `k v`. -/
theorem withVec32_eq {α : Type _} (v : Vec32 ℕ) (k : Vec32 ℕ → α) : withVec32 v k = k v := by
  cases v; simp only [withVec32, withVec16_eq]

/-! ### Kernel-accelerated bitmask operations

`kTestBit`, `kShl`, `kShr`, `kAnd` and `kOr` are the native `Nat` operations. On closed numerals
the kernel evaluates `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.land` and `Nat.lor` with GMP
arithmetic, so the kernel-evaluated checkers never unfold their recursive definitions.

The bridge lemmas `kTestBit_eq`, `kShl_eq`, `kShr_eq`, `kAnd_eq` and `kOr_eq` are proved by
`(rfl)` rather than `rfl`: a syntactic `:= rfl` would tag them `@[defeq]`, and `simp` would then
rewrite `if kTestBit m k = true then …` without updating the `Decidable` instance. -/

/-- Bit `k` of `m`, as tested by the kernel-evaluated checkers (`Nat.testBit`). -/
@[inline] def kTestBit (m k : ℕ) : Bool := m.testBit k

/-- Left shift `m <<< k`, as used by the kernel-evaluated checkers. -/
@[inline] def kShl (m k : ℕ) : ℕ := m <<< k

/-- Right shift `m >>> k`, as used by the kernel-evaluated checkers. -/
@[inline] def kShr (m k : ℕ) : ℕ := m >>> k

/-- Bitwise conjunction `a &&& b`, as used by the kernel-evaluated checkers. -/
def kAnd (a b : ℕ) : ℕ := a &&& b

/-- Bitwise disjunction `a ||| b`, as used by the kernel-evaluated checkers. -/
def kOr (a b : ℕ) : ℕ := a ||| b

/-- `2 ^ 32 - 1`: the mask of bit positions `0` to `31`. -/
@[inline] def mask32 : ℕ := 0xFFFFFFFF
/-- Complement of `m` within bit positions `0` to `31`, `2 ^ 32 - 1 - m % 2 ^ 32`: bit `j < 32` is
`!m.testBit j` (`testBit_compl32`), and every higher bit is `0`. -/
@[inline] def compl32 (m : ℕ) : ℕ := 0xFFFFFFFF - (m % 4294967296)
/-- `m` with the bits of `rem` cleared, restricted to bit positions `0` to `31`: bit `j < 32` is
`m.testBit j && !rem.testBit j` (`testBit_clearMask32`), and every higher bit is `0`. -/
@[inline] def clearMask32 (m rem : ℕ) : ℕ := kAnd m (compl32 rem)

/-- `2 ^ 16 - 1`: the mask of bit positions `0` to `15`. -/
@[inline] def mask16 : ℕ := 0xFFFF
/-- Complement of `m` within bit positions `0` to `15`, `2 ^ 16 - 1 - m % 2 ^ 16`: bit `j < 16` is
`!m.testBit j` (`testBit_compl16`), and every higher bit is `0`. -/
@[inline] def compl16 (m : ℕ) : ℕ := 0xFFFF - (m % 65536)

/-- The number of set bits of `b` among bit positions `0` to `7`. -/
def pop8 (b : ℕ) : ℕ :=
  withNat b fun b =>
  (b % 2) + ((b / 2) % 2) + ((b / 4) % 2) + ((b / 8) % 2) +
  ((b / 16) % 2) + ((b / 32) % 2) + ((b / 64) % 2) + ((b / 128) % 2)

/-- The number of set bits of `m` among bit positions `0` to `31`, summed over four bytes
(`pop32_eq_card_range32`). -/
def pop32 (m : ℕ) : ℕ :=
  withNat m fun m =>
  pop8 (m % 256) + pop8 ((m / 256) % 256) +
  pop8 ((m / 65536) % 256) + pop8 ((m / 16777216) % 256)

/-! ### `anyBit16` and 16-vertex Clebsch embedding oracle -/

/-- Whether some position `t < 16` has bit `t` of `cm` set and `body t = true`; groups of four
positions with no set bit in `cm` are skipped. -/
def anyBit16 (cm : ℕ) (body : ℕ → Bool) : Bool :=
  withNat cm fun cm =>
  (if kAnd cm 0x000F != 0 then
    (kTestBit cm 0 && body 0) || (kTestBit cm 1 && body 1) ||
    (kTestBit cm 2 && body 2) || (kTestBit cm 3 && body 3)
   else false) ||
  (if kAnd cm 0x00F0 != 0 then
    (kTestBit cm 4 && body 4) || (kTestBit cm 5 && body 5) ||
    (kTestBit cm 6 && body 6) || (kTestBit cm 7 && body 7)
   else false) ||
  (if kAnd cm 0x0F00 != 0 then
    (kTestBit cm 8 && body 8) || (kTestBit cm 9 && body 9) ||
    (kTestBit cm 10 && body 10) || (kTestBit cm 11 && body 11)
   else false) ||
  (if kAnd cm 0xF000 != 0 then
    (kTestBit cm 12 && body 12) || (kTestBit cm 13 && body 13) ||
    (kTestBit cm 14 && body 14) || (kTestBit cm 15 && body 15)
   else false)

/-- Entry `t` is the 16-bit mask of the vertices `s ≠ t` with `clebschT16 t s = 0`. -/
def t16Nbr0 : Vec16 ℕ :=
  ⟨⟨⟨0x3e, 0x2941, 0x9241, 0x5501⟩, ⟨0xa481, 0x4a81, 0x4486, 0x1170⟩,
    ⟨0x828a, 0x2524, 0xa58, 0x9422⟩, ⟨0x288c, 0x5212, 0xa068, 0x4914⟩⟩⟩

/-- Entry `t` is the 16-bit mask of the vertices `s ≠ t` with `clebschT16 t s = 1`. -/
def t16Nbr1 : Vec16 ℕ :=
  ⟨⟨⟨0x7c0, 0x12a4, 0xd0a, 0x80d4⟩, ⟨0x4328, 0x2452, 0x1829, 0x600b⟩,
    ⟨0x3015, 0x8813, 0xc025, 0x6244⟩, ⟨0xc142, 0x89a0, 0x1c90, 0x3608⟩⟩⟩

/-- Entry `t` is the 16-bit mask of the vertices `s ≠ t` with `clebschT16 t s = 2`. -/
def t16Nbr2 : Vec16 ℕ :=
  ⟨⟨⟨0xf800, 0xc418, 0x60b0, 0x2a22⟩, ⟨0x1846, 0x910c, 0xa310, 0x8e04⟩,
    ⟨0x4c60, 0x50c8, 0x3182, 0x199⟩, ⟨0x631, 0x44d, 0x307, 0xe3⟩⟩⟩

/-- Entry `t` is the 16-bit mask of the vertices `s ≠ t` with `clebschU16 t s = 0`. -/
def u16Nbr0 : Vec16 ℕ :=
  ⟨⟨⟨0x9502, 0x6a01, 0x6508, 0x9a04⟩, ⟨0x5920, 0xa610, 0x5680, 0xa940⟩,
    ⟨0x295, 0x16a, 0x865, 0x49a⟩, ⟨0x2059, 0x10a6, 0x8056, 0x40a9⟩⟩⟩

/-- Entry `t` is the 16-bit mask of the vertices `s ≠ t` with `clebschU16 t s = 1`. -/
def u16Nbr1 : Vec16 ℕ :=
  ⟨⟨⟨0x288c, 0x144c, 0x8223, 0x4113⟩, ⟨0x82c8, 0x41c4, 0x2832, 0x1431⟩,
    ⟨0x8c28, 0x4c14, 0x2382, 0x1341⟩, ⟨0xc882, 0xc441, 0x3228, 0x3114⟩⟩⟩

/-- Entry `t` is the 16-bit mask of the vertices `s ≠ t` with `clebschU16 t s = 2`. -/
def u16Nbr2 : Vec16 ℕ :=
  ⟨⟨⟨0x4270, 0x81b0, 0x18d0, 0x24e0⟩, ⟨0x2407, 0x180b, 0x810d, 0x420e⟩,
    ⟨0x7042, 0xb081, 0xd018, 0xe024⟩, ⟨0x724, 0xb18, 0xd81, 0xe42⟩⟩⟩

/-- The union of the masks `n0.get t`, `n1.get t`, `n2.get t` over the colours `c < 3` whose bit is
set in `al`. With the neighbour masks of `clebschT16` or `clebschU16` it is the set of template
vertices `s ≠ t` whose edge `t s` has a colour in `al`. -/
def matchNbrMask (n0 n1 n2 : Vec16 ℕ) (t al : ℕ) : ℕ :=
  withNat t fun t =>
  withNat al fun al =>
  kOr (kOr (if kAnd al 1 != 0 then n0.get t else 0)
           (if kAnd al 2 != 0 then n1.get t else 0))
      (if kAnd al 4 != 0 then n2.get t else 0)

/-- Forward check of the embedding search `btEmbed` after the current pattern vertex is sent to
template vertex `t`: for each later pattern vertex `s` among `s2, …, s2 + rem - 1` whose
allowed-colour mask `a = subRow.get s` is not `7`, intersects its candidate mask with
`matchNbrMask n0 n1 n2 t a`. Returns `none` as soon as such an intersection has no vertex outside
`usedNext`, and the updated candidate masks otherwise. -/
def filterFutureCand (n0 n1 n2 : Vec16 ℕ) (subRow : Vec16 ℕ) (t usedNext s2 rem : ℕ)
    (cand : Vec16 ℕ) : Option (Vec16 ℕ) :=
  match rem with
  | 0 => some cand
  | r + 1 =>
    withNat (subRow.get s2) fun al =>
    if al == 7 then
      filterFutureCand n0 n1 n2 subRow t usedNext (s2 + 1) r cand
    else
      withNat (kAnd (cand.get s2) (matchNbrMask n0 n1 n2 t al)) fun nc =>
      if kAnd nc (compl16 usedNext) == 0 then none
      else filterFutureCand n0 n1 n2 subRow t usedNext (s2 + 1) r (cand.set s2 nc)

/-- Backtracking search used by `canEmbed16On`: sends the pattern vertices `step, step + 1, …`
(`rem` of them) one at a time to template vertices in their candidate masks `cand` and outside
`used`, and after each choice prunes the later candidates with `filterFutureCand` against the
allowed-colour row `subMat.get step`. Returns `true` when all `rem` vertices are placed. The
argument `mk` is not used. -/
def btEmbed (n0 n1 n2 : Vec16 ℕ) (mk : ℕ) (subMat : Vec16 (Vec16 ℕ)) :
    ℕ → ℕ → ℕ → Vec16 ℕ → Bool
  | 0, _, _, _ => true
  | rem + 1, step, used, cand =>
    let cm := kAnd (cand.get step) (compl16 used)
    let subRow := subMat.get step
    anyBit16 cm fun t =>
      withNat (kOr used (kShl 1 t)) fun usedNext =>
      match filterFutureCand n0 n1 n2 subRow t usedNext (step + 1) rem cand with
      | none => false
      | some nxt => withVec16 nxt (btEmbed n0 n1 n2 mk subMat rem (step + 1) usedNext)

/-- Whether one of the entries `j, …, j + remJ - 1` of `row` is `0`. -/
def hasEmptyLoopJ (row : Vec16 ℕ) (j remJ : ℕ) : Bool :=
  match remJ with
  | 0 => false
  | rJ + 1 =>
    if row.get j == 0 then true
    else hasEmptyLoopJ row (j + 1) rJ

/-- Whether some row `i' ∈ {i, …, i + remI - 1}` of `subMat` has an entry `0` at a column
`j` with `i' < j < sz`. -/
def hasEmptyLoopI (sz : ℕ) (subMat : Vec16 (Vec16 ℕ)) (i remI : ℕ) : Bool :=
  match remI with
  | 0 => false
  | rI + 1 =>
    if hasEmptyLoopJ (subMat.get i) (i + 1) (sz - (i + 1)) then true
    else hasEmptyLoopI sz subMat (i + 1) rI

/-- Whether some pair `i < j < sz` has an empty allowed-colour mask, `(subMat.get i).get j = 0`. -/
def hasEmptySubPair (sz : ℕ) (subMat : Vec16 (Vec16 ℕ)) : Bool :=
  hasEmptyLoopI sz subMat 0 sz

/-- Backtracking search (`btEmbed`) for an injective map of the pattern vertices `0, …, sz - 1`
into `clebschU16` (when `isU`) or `clebschT16`, with pattern vertex `0` sent to template vertex
`0`, under which the template colour of every edge `i < j` lies in the 3-bit mask
`(subMat.get i).get j`. -/
def canEmbed16On (isU : Bool) (sz : ℕ) (subMat : Vec16 (Vec16 ℕ)) : Bool :=
  let n0 := if isU then u16Nbr0 else t16Nbr0
  let n1 := if isU then u16Nbr1 else t16Nbr1
  let n2 := if isU then u16Nbr2 else t16Nbr2
  let ic := (Vec16.replicate 0xFFFF).set 0 1
  btEmbed n0 n1 n2 sz subMat sz 0 0 ic

/-- Test for an injective map of the `sz` pattern vertices into `clebschT16` or `clebschU16` under
which the template colour of every edge `i < j` lies in the 3-bit mask `(subMat.get i).get j`. It
returns `false` when `sz > 16` or some mask is empty, `true` when `sz ≤ 1` or (with no empty mask)
`sz = 2`, and otherwise runs `canEmbed16On` for both colourings. Only completeness is proved
(`canEmbed16_complete`), so a `false` answer certifies that no such map exists. -/
def canEmbed16 (sz : ℕ) (subMat : Vec16 (Vec16 ℕ)) : Bool :=
  if sz > 16 then false
  else if sz <= 1 then true
  else if hasEmptySubPair sz subMat then false
  else if sz == 2 then true
  else canEmbed16On false sz subMat || canEmbed16On true sz subMat

/-- The colour with index `lc` among the colours other than `q`, in increasing order: `lc` when
`lc < q`, else `lc + 1` (the natural-number form of `q.succAbove`). -/
@[inline] def palAt (q lc : ℕ) : ℕ :=
  if lc < q then lc else lc + 1

/-! ### `Dom4` candidate domain and invariants -/

/-- Bitmask domain of a partial 4-colouring on `V ≤ 32` vertices: for each colour `c < 4`, row `x`
of its allow vector is the mask of the vertices `y` for which colour `c` is still possible on edge
`x y`; `exc` records an `ExcInv` state for each vertex. -/
structure Dom4 where
  /-- The number of vertices. -/
  V : ℕ
  /-- Allow vector of colour `0`, one row mask per vertex. -/
  a0 : Vec32 ℕ
  /-- Allow vector of colour `1`, one row mask per vertex. -/
  a1 : Vec32 ℕ
  /-- Allow vector of colour `2`, one row mask per vertex. -/
  a2 : Vec32 ℕ
  /-- Allow vector of colour `3`, one row mask per vertex. -/
  a3 : Vec32 ℕ
  /-- `ExcInv` state of each vertex: `e < 4` (colour `e` has degree at most `14`, the others at
  least `15`), `4` (all four degrees at least `15`) or `e ≥ 5` (no information). -/
  exc : Vec32 ℕ

namespace Dom4

/-- The allow vector of colour `c`; every index `c ≥ 3` selects colour `3`. -/
@[inline] def getAllowVec (d : Dom4) (c : ℕ) : Vec32 ℕ :=
  match c with
  | 0 => d.a0
  | 1 => d.a1
  | 2 => d.a2
  | _ => d.a3

/-- `d` with the allow vector of colour `c` replaced by `v`; every index `c ≥ 3` selects colour
`3`. -/
@[inline] def setAllowVec (d : Dom4) (c : ℕ) (v : Vec32 ℕ) : Dom4 :=
  match c with
  | 0 => { d with a0 := v }
  | 1 => { d with a1 := v }
  | 2 => { d with a2 := v }
  | _ => { d with a3 := v }

/-- Row `x` of the allow vector of colour `c`: the mask of the vertices `y` for which colour `c` is
still possible on edge `x y`. -/
@[inline] def getAllow (d : Dom4) (c x : ℕ) : ℕ :=
  (d.getAllowVec c).get x

/-- The union of row `x` of the allow vectors of the three colours other than `c`. -/
@[inline] def others (d : Dom4) (c x : ℕ) : ℕ :=
  match c with
  | 0 => kOr (kOr (d.getAllow 1 x) (d.getAllow 2 x)) (d.getAllow 3 x)
  | 1 => kOr (kOr (d.getAllow 0 x) (d.getAllow 2 x)) (d.getAllow 3 x)
  | 2 => kOr (kOr (d.getAllow 0 x) (d.getAllow 1 x)) (d.getAllow 3 x)
  | _ => kOr (kOr (d.getAllow 0 x) (d.getAllow 1 x)) (d.getAllow 2 x)

/-- The edges at `x` forced to colour `c`: the mask of the vertices `y ≠ x` below `V` (and below
`32`) for which colour `c` and no other colour is still possible on edge `x y`. -/
@[inline] def forced (d : Dom4) (c x : ℕ) : ℕ :=
  kAnd (kAnd (kAnd ((kShl 1 d.V) - 1) (compl32 (kShl 1 x))) (d.getAllow c x))
       (compl32 (d.others c x))

/-- The 4-bit mask of the colours still possible on edge `a b`: bit `c` is bit `b` of
`d.getAllow c a`. -/
@[inline] def edgeDom (d : Dom4) (a b : ℕ) : ℕ :=
  kOr (kOr (kOr (if kTestBit (d.getAllow 0 a) b then 1 else 0)
                (if kTestBit (d.getAllow 1 a) b then 2 else 0))
           (if kTestBit (d.getAllow 2 a) b then 4 else 0))
      (if kTestBit (d.getAllow 3 a) b then 8 else 0)

/-- `d` with the `ExcInv` state of vertex `x` set to `e`. -/
@[inline] def setExc (d : Dom4) (x e : ℕ) : Dom4 :=
  { d with exc := d.exc.set x e }

/-- Removes colour `c` from edge `a b`, in row `a` and in row `b` of its allow vector; no change
when `a = b`. -/
def clearEdge (d : Dom4) (c a b : ℕ) : Dom4 :=
  if a == b then d
  else
    let v := d.getAllowVec c
    withNat (clearMask32 (v.get a) (kShl 1 b)) fun ra =>
    withNat (clearMask32 (v.get b) (kShl 1 a)) fun rb =>
    d.setAllowVec c ((v.set a ra).set b rb)

/-- Fixes edge `a b` to colour `c` by removing the other three colours. -/
@[inline] def pinEdge (d : Dom4) (a b c : ℕ) : Dom4 :=
  match c with
  | 0 => ((d.clearEdge 1 a b).clearEdge 2 a b).clearEdge 3 a b
  | 1 => ((d.clearEdge 0 a b).clearEdge 2 a b).clearEdge 3 a b
  | 2 => ((d.clearEdge 0 a b).clearEdge 1 a b).clearEdge 3 a b
  | _ => ((d.clearEdge 0 a b).clearEdge 1 a b).clearEdge 2 a b

/-- `withDom4 d k` is `k d` (`withDom4_eq`); every field of `d` is first evaluated with `withNat`
and `withVec32`. -/
def withDom4 {α : Type _} (d : Dom4) (k : Dom4 → α) : α :=
  withNat d.V fun V =>
  withVec32 d.a0 fun a0 =>
  withVec32 d.a1 fun a1 =>
  withVec32 d.a2 fun a2 =>
  withVec32 d.a3 fun a3 =>
  withVec32 d.exc fun exc =>
  k ⟨V, a0, a1, a2, a3, exc⟩

/-- `withDom4 d k` is `k d`. -/
theorem withDom4_eq {α : Type _} (d : Dom4) (k : Dom4 → α) : withDom4 d k = k d := by
  cases d; simp only [withDom4, withNat_eq, withVec32_eq]

/-- Removes colour `c` from every edge `x y` with `y < V`, `y ≠ x` and bit `y` of `mask` set. -/
def clearRowMask (d : Dom4) (c x mask : ℕ) : Dom4 :=
  let rec /-- Processes the vertices `y, …, y + rem - 1` of the row of `x`. -/
    loop (y rem : ℕ) (acc : Dom4) : Dom4 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      if y != x && kTestBit mask y && kTestBit (acc.getAllow c x) y then
        withDom4 (acc.clearEdge c x y) (loop (y + 1) r)
      else
        loop (y + 1) r acc
  loop 0 d.V d

/-- Triangle rule at vertex `x` for colour `c`: for every two distinct vertices `u`, `y` whose edges
to `x` are both forced to colour `c`, removes colour `c` from edge `u y`. -/
def applyTriStar (d : Dom4) (x c : ℕ) : Dom4 :=
  withNat (d.forced c x) fun fc =>
  let rec /-- Applies the triangle rule at `x` for the vertices `u, …, u + rem - 1`. -/
    loop (u rem : ℕ) (acc : Dom4) : Dom4 :=
    match rem with
    | 0 => acc
    | r + 1 =>
      let acc' := if kTestBit fc u then acc.clearRowMask c u fc else acc
      loop (u + 1) r acc'
  loop 0 d.V d

/-- The domain on `V` vertices in which every colour is possible on every edge `x y` with `x ≠ y`
and `x, y < V`, and every vertex has `ExcInv` state `5` (no information). -/
def allDom (V : ℕ) : Dom4 :=
  let vmask := (1 <<< V) - 1
  let rec /-- Sets the rows `x, …, x + rem - 1` of `v` to `vmask` without bit `x`. -/
    buildVec (x rem : ℕ) (v : Vec32 ℕ) : Vec32 ℕ :=
    match rem with
    | 0 => v
    | r + 1 => buildVec (x + 1) r (v.set x (clearMask32 vmask (1 <<< x)))
  let v0 := buildVec 0 V (Vec32.replicate 0)
  ⟨V, v0, v0, v0, v0, Vec32.replicate 5⟩

end Dom4

/-! ### Packed 6-bit core representation and `HTree` verifier -/

/-- Vertex `i` of a packed core list of 6-bit fields: field `i` of `coreLo` when `i < 10`, else
field `i - 10` of `coreHi`. -/
@[inline] def coreVert (coreLo coreHi i : ℕ) : ℕ :=
  if i < 10 then (coreLo / (2 ^ (6 * i))) % 64
  else (coreHi / (2 ^ (6 * (i - 10)))) % 64

/-- Checks that the core vertices `i, …, i + rem - 1` lie in `validMask`, are pairwise distinct, and
lie outside `seen`. -/
def checkCoreLoop (validMask coreLo coreHi i rem seen : ℕ) : Bool :=
  match rem with
  | 0 => true
  | r + 1 =>
    let v := coreVert coreLo coreHi i
    if !kTestBit validMask v || kTestBit seen v then false
    else checkCoreLoop validMask coreLo coreHi (i + 1) r (kOr seen (kShl 1 v))

/-- Checks that `2 ≤ mk ≤ 16` and that the first `mk` core vertices are pairwise distinct elements
of `validMask`. -/
def checkCoreSub (validMask mk coreLo coreHi : ℕ) : Bool :=
  (2 <= mk && mk <= 16) && checkCoreLoop validMask coreLo coreHi 0 mk 0

/-- Translates a 4-colour mask `gd` into a 3-colour mask over the colours other than `q`, numbered
`0, 1, 2` in increasing order: bit `lc` is bit `palAt q lc` of `gd`. -/
def localMaskOfDom (q gd : ℕ) : ℕ :=
  withNat gd fun gd =>
  kOr (kOr (if kTestBit gd (palAt q 0) then 1 else 0)
           (if kTestBit gd (palAt q 1) then 2 else 0))
      (if kTestBit gd (palAt q 2) then 4 else 0)

/-- Fills entries `j, …, j + rem - 1` of `row`: entry `j'` is the 3-colour mask (relative to `q`) of
the edge from `u` to core vertex `j'`, read from `d.edgeDom`; when `useOv` holds, the edge between
`ovA` and `ovB` is treated as having the single colour `ovC`. -/
def buildSubRow (d : Dom4) (q : ℕ) (useOv : Bool) (ovA ovB ovC : ℕ)
    (coreLo coreHi u j rem : ℕ) (row : Vec16 ℕ) : Vec16 ℕ :=
  match rem with
  | 0 => row
  | r + 1 =>
    withNat (coreVert coreLo coreHi j) fun v =>
    let gd :=
      if useOv && ((u == ovA && v == ovB) || (u == ovB && v == ovA)) then kShl 1 ovC
      else d.edgeDom u v
    withNat (localMaskOfDom q gd) fun loc =>
    buildSubRow d q useOv ovA ovB ovC coreLo coreHi u (j + 1) r (row.set j loc)

/-- The upper-triangular matrix of the 3-colour masks (relative to `q`) of the edges between the
first `mk` core vertices, row by row with `buildSubRow`; entry `(i, j)` for `i < j < mk` is given by
`buildSubMat_get`. -/
def buildSubMat (d : Dom4) (q : ℕ) (useOv : Bool) (ovA ovB ovC : ℕ)
    (mk coreLo coreHi : ℕ) : Vec16 (Vec16 ℕ) :=
  let rec /-- Fills the rows `i, …, i + rem - 1` of `mat` with `buildSubRow`. -/
    loop (i rem : ℕ) (mat : Vec16 (Vec16 ℕ)) : Vec16 (Vec16 ℕ) :=
    match rem with
    | 0 => mat
    | r + 1 =>
      let u := coreVert coreLo coreHi i
      let row := buildSubRow d q useOv ovA ovB ovC coreLo coreHi u (i + 1) (mk - (i + 1))
        (Vec16.replicate 0)
      withVec16 row fun row' => loop (i + 1) r (mat.set i row')
  loop 0 mk (Vec16.replicate (Vec16.replicate 0))

/-- Explicit contradiction and propagation certificate tree for one bounded model, checked by
`checkHTree`. -/
inductive HTree where
  /-- Never accepted by `checkHTree`. -/
  | skip : HTree
  /-- Some edge `x y` with `y ≠ x`, `y < V` has no possible colour left. -/
  | deadRow (x : ℕ) : HTree
  /-- More than `16` edges at `x` are forced to colour `c`, against `degCol4_le_16`. -/
  | degOver16 (x c : ℕ) : HTree
  /-- The `ExcInv` state `e < 4` of `x` bounds its colour-`e` degree by `14`, but more than `14`
  edges at `x` are forced to colour `e`. -/
  | excOver14 (x : ℕ) : HTree
  /-- `u` is a forced colour-`q` neighbour of `x`, `c2 ≠ q`, and more than `5` vertices are forced
  to colour `c2` from `u` and to colour `q` from `x`, against `subdeg_nbhd4_le_5`. -/
  | subdegOver5 (x q u c2 : ℕ) : HTree
  /-- The colour-`q` degree of `x` is at least `15` (`hasDegGe15Witness`), but `mk` forced
  colour-`q` neighbours of `x`, packed in `coreLo`, admit no embedding into a Clebsch colouring
  (`checkFailCore`). -/
  | failContra10 (x q mk coreLo : ℕ) : HTree
  /-- As `failContra10`, with the core packed in `coreLo` and `coreHi`. -/
  | failContra16 (x q mk coreLo coreHi : ℕ) : HTree
  /-- Apply the triangle rule `Dom4.applyTriStar` at `x` for colour `c`, then check `next`. -/
  | triStar (x c : ℕ) (next : HTree) : HTree
  /-- Exactly `16` edges at `x` are forced to colour `c`; remove colour `c` from every other edge at
  `x`, then check `next`. -/
  | deg16Clear (x c : ℕ) (next : HTree) : HTree
  /-- For the `ExcInv` state `e < 4` of `x`, exactly `14` edges at `x` are forced to colour `e`;
  remove colour `e` from every other edge at `x`, then check `next`. -/
  | exc14Clear (x : ℕ) (next : HTree) : HTree
  /-- `u` is a forced colour-`q` neighbour of `x`, `c2 ≠ q`, and exactly `5` vertices are forced to
  colour `c2` from `u` and to colour `q` from `x`; remove colour `c2` from the edges from `u` to the
  other forced colour-`q` neighbours of `x`, then check `next`. -/
  | subdeg5Clear (x q u c2 : ℕ) (next : HTree) : HTree
  /-- The `ExcInv` state of `x` is `q` or at least `5`, and a core packed in `coreLo` shows
  (`checkFailCore`) that the colour-`q` degree of `x` is at most `14`; record state `q` for `x`,
  then check `next`. -/
  | failExc10 (x q mk coreLo : ℕ) (next : HTree) : HTree
  /-- As `failExc10`, with the core packed in `coreLo` and `coreHi`. -/
  | failExc16 (x q mk coreLo coreHi : ℕ) (next : HTree) : HTree
  /-- Colour `c` is impossible on edge `a b` (`checkEraseStep`, with the core packed in `coreLo`);
  remove it, then check `next`. -/
  | erase10 (x q a b c mk coreLo : ℕ) (next : HTree) : HTree
  /-- As `erase10`, with the core packed in `coreLo` and `coreHi`. -/
  | erase16 (x q a b c mk coreLo coreHi : ℕ) (next : HTree) : HTree
  /-- Case split on the colour of edge `a b` (`a < b < V`): for every colour `c` still possible on
  `a b`, the branch for `c` must refute the domain with `a b` pinned to `c`. -/
  | splitEdge (a b : ℕ) (b0 b1 b2 b3 : HTree) : HTree
  /-- Case split on the `ExcInv` state of `x`: if the recorded state `cur` is below `5`, only the
  branch for `cur` is checked; otherwise, for each `i ≤ 4`, the branch for `i` must refute the
  domain with state `i` recorded for `x`. -/
  | splitExc (x : ℕ) (e0 e1 e2 e3 e4 : HTree) : HTree

/-- Checks that `x < V`, `q < 4`, that the first `sz` packed core vertices are distinct vertices
whose edges to `x` are forced to colour `q`, and that their 3-colour edge masks (relative to `q`)
admit no embedding into `clebschT16` or `clebschU16` (`canEmbed16` is `false`). For a triangle-free
colouring satisfying `d`, success shows that the colour-`q` degree of `x` is at most `14` (via
`embeds_of_degCol4_ge_15`). -/
@[inline] def checkFailCore (d : Dom4) (x q sz coreLo coreHi : ℕ) : Bool :=
  let fq := d.forced q x
  x < d.V && q < 4 &&
  checkCoreSub fq sz coreLo coreHi &&
  !canEmbed16 sz (buildSubMat d q false 0 0 0 sz coreLo coreHi)

/-- A sufficient condition, read from `d`, for the colour-`q` degree of `x` to be at least `15`: at
least `15` edges at `x` are forced to colour `q`, or the `ExcInv` state of `x` is `4`, or it is some
`e < 4` with `e ≠ q`. -/
@[inline] def hasDegGe15Witness (d : Dom4) (x q : ℕ) : Bool :=
  let fq := d.forced q x
  let e := d.exc.get x
  pop32 fq >= 15 || e == 4 || (e < 4 && e != q)

/-- Checks that colour `c` is impossible on edge `a b` (`a ≠ b`): the colour-`q` degree of `x` is at
least `15` (`hasDegGe15Witness`), the packed core lies in the forced colour-`q` neighbourhood of `x`
(extended by `b` when `a = x` and `c = q`, by `a` when `b = x` and `c = q`), and with edge `a b`
given colour `c` the core admits no embedding into `clebschT16` or `clebschU16`. -/
def checkEraseStep (d : Dom4) (x q a b c sz coreLo coreHi : ℕ) : Bool :=
  withNat (d.forced q x) fun fq =>
  withNat (if a == x && c == q then kOr fq (kShl 1 b)
           else if b == x && c == q then kOr fq (kShl 1 a)
           else fq) fun validV =>
  x < d.V && q < 4 && a < d.V && b < d.V && a != b && c < 4 &&
  hasDegGe15Witness d x q &&
  checkCoreSub validV sz coreLo coreHi &&
  !canEmbed16 sz (buildSubMat d q true a b c sz coreLo coreHi)

/-- Kernel-evaluated verifier of the refutation tree `t` from the domain `d`: each node checks its
local deduction (see the constructors of `HTree`) and recurses on the updated domains. By
`checkHTree_sound`, `true` rules out every triangle-free 4-colouring of `K_62` with an injective
`emb` satisfying `d`. -/
def checkHTree (d : Dom4) : HTree → Bool
  | .skip => false
  | .deadRow x =>
    let vmask := (kShl 1 d.V) - 1
    let u := kAnd (kOr (kOr (kOr (kOr (d.getAllow 0 x) (d.getAllow 1 x))
                                 (d.getAllow 2 x)) (d.getAllow 3 x))
                       (kShl 1 x)) vmask
    x < d.V && u != vmask
  | .degOver16 x c =>
    x < d.V && c < 4 && pop32 (d.forced c x) > 16
  | .excOver14 x =>
    withNat (d.exc.get x) fun e =>
    x < d.V && e < 4 && pop32 (d.forced e x) > 14
  | .subdegOver5 x q u c2 =>
    withNat (d.forced q x) fun fq =>
    x < d.V && q < 4 && u < d.V && c2 < 4 && c2 != q &&
    kTestBit fq u && pop32 (kAnd (d.forced c2 u) fq) > 5
  | .failContra10 x q sz coreLo =>
    hasDegGe15Witness d x q && checkFailCore d x q sz coreLo 0
  | .failContra16 x q sz coreLo coreHi =>
    hasDegGe15Witness d x q && checkFailCore d x q sz coreLo coreHi
  | .triStar x c next =>
    x < d.V && c < 4 && Dom4.withDom4 (d.applyTriStar x c) fun d' => checkHTree d' next
  | .deg16Clear x c next =>
    withNat (d.forced c x) fun fc =>
    x < d.V && c < 4 && pop32 fc == 16 &&
    Dom4.withDom4 (d.clearRowMask c x (kAnd (kAnd ((kShl 1 d.V) - 1) (compl32 fc))
      (compl32 (kShl 1 x)))) fun d' => checkHTree d' next
  | .exc14Clear x next =>
    withNat (d.exc.get x) fun e =>
    withNat (d.forced e x) fun fc =>
    x < d.V && e < 4 && pop32 fc == 14 &&
    Dom4.withDom4 (d.clearRowMask e x (kAnd (kAnd ((kShl 1 d.V) - 1) (compl32 fc))
      (compl32 (kShl 1 x)))) fun d' => checkHTree d' next
  | .subdeg5Clear x q u c2 next =>
    withNat (d.forced q x) fun fq =>
    withNat (d.forced c2 u) fun fc2 =>
    x < d.V && q < 4 && u < d.V && c2 < 4 && c2 != q &&
    kTestBit fq u && pop32 (kAnd fc2 fq) == 5 &&
    Dom4.withDom4 (d.clearRowMask c2 u (kAnd (kAnd fq (compl32 fc2)) (compl32 (kShl 1 u))))
      fun d' => checkHTree d' next
  | .failExc10 x q sz coreLo next =>
    withNat (d.exc.get x) fun e =>
    (e >= 5 || e == q) && checkFailCore d x q sz coreLo 0 &&
    Dom4.withDom4 (d.setExc x q) fun d' => checkHTree d' next
  | .failExc16 x q sz coreLo coreHi next =>
    withNat (d.exc.get x) fun e =>
    (e >= 5 || e == q) && checkFailCore d x q sz coreLo coreHi &&
    Dom4.withDom4 (d.setExc x q) fun d' => checkHTree d' next
  | .erase10 x q a b c sz coreLo next =>
    checkEraseStep d x q a b c sz coreLo 0 &&
    Dom4.withDom4 (d.clearEdge c a b) fun d' => checkHTree d' next
  | .erase16 x q a b c sz coreLo coreHi next =>
    checkEraseStep d x q a b c sz coreLo coreHi &&
    Dom4.withDom4 (d.clearEdge c a b) fun d' => checkHTree d' next
  | .splitEdge a b b0 b1 b2 b3 =>
    withNat (d.edgeDom a b) fun m =>
    a < b && b < d.V &&
    (!(kTestBit m 0) || Dom4.withDom4 (d.pinEdge a b 0) fun d' => checkHTree d' b0) &&
    (!(kTestBit m 1) || Dom4.withDom4 (d.pinEdge a b 1) fun d' => checkHTree d' b1) &&
    (!(kTestBit m 2) || Dom4.withDom4 (d.pinEdge a b 2) fun d' => checkHTree d' b2) &&
    (!(kTestBit m 3) || Dom4.withDom4 (d.pinEdge a b 3) fun d' => checkHTree d' b3)
  | .splitExc x e0 e1 e2 e3 e4 =>
    withNat (d.exc.get x) fun cur =>
    x < d.V &&
    (if cur < 5 && cur != 0 then true else Dom4.withDom4 (d.setExc x 0) fun d' => checkHTree d' e0) &&
    (if cur < 5 && cur != 1 then true else Dom4.withDom4 (d.setExc x 1) fun d' => checkHTree d' e1) &&
    (if cur < 5 && cur != 2 then true else Dom4.withDom4 (d.setExc x 2) fun d' => checkHTree d' e2) &&
    (if cur < 5 && cur != 3 then true else Dom4.withDom4 (d.setExc x 3) fun d' => checkHTree d' e3) &&
    (if cur < 5 && cur != 4 then true else Dom4.withDom4 (d.setExc x 4) fun d' => checkHTree d' e4)

/-! ### Canonical Mode-1 model domain initialization and shard verifier -/

/-- Packed `Vec16 ℕ` template rows (2 bits per vertex) for O(1) template colour lookup. -/
def t16RowVec : Vec16 ℕ :=
  ⟨⟨⟨0xaa955000, 0xa1244690, 0x28518a44, 0x48885918⟩,
    ⟨0x12852468, 0x861211a4, 0x894a0641, 0x94a80065⟩,
    ⟨0x25a02911, 0x6240a185, 0x5a028419, 0x14069292⟩,
    ⟨0x50291a06, 0x406164a2, 0x15a412a, 0x514a84a⟩⟩⟩

/-- Packed `Vec16 ℕ` rows (2 bits per vertex) of `clebschU16`, the counterpart of `t16RowVec`. -/
def u16RowVec : Vec16 ℕ :=
  ⟨⟨⟨0x24486a50, 0x81129a50, 0x4284a605, 0x1821a905⟩,
    ⟨0x4824506a, 0x1281509a, 0x844205a6, 0x211805a9⟩,
    ⟨0x6a502448, 0x9a508112, 0xa6054284, 0xa9051821⟩,
    ⟨0x506a4824, 0x509a1281, 0x5a68442, 0x5a92118⟩⟩⟩

/-- The colour of edge `x y` in `clebschU16` (when `isU`) or `clebschT16`, read from the packed
rows; `0` when `x = y`. -/
@[inline] def tmplCol (isU : Bool) (x y : ℕ) : ℕ :=
  if x == y then 0
  else
    let row := if isU then u16RowVec.get x else t16RowVec.get x
    (row / (2 ^ (2 * y))) % 4

/-- Specification of a canonical Mode-1 overlap model `(k, iu, iv, au, av)` (`V = 34 - k`). -/
structure ModelSpec where
  /-- The number of common colour-`3` neighbours of the roots `0` and `1`; the model has `34 - k`
  vertices. -/
  k : ℕ
  /-- Template of the colour-`3` neighbourhood of root `0`: `clebschU16` when `iu = 1`, else
  `clebschT16`. -/
  iu : ℕ
  /-- Template of the colour-`3` neighbourhood of root `1`, coded as `iu`. -/
  iv : ℕ
  /-- The template vertices of root `0` that are common neighbours, in the order of the model
  vertices `2, 3, …`. -/
  au : List ℕ
  /-- The template vertices of root `1` that are common neighbours, in the order of the model
  vertices `2, 3, …`. -/
  av : List ℕ
  deriving DecidableEq

/-- For `lst = [x₀, x₁, …]`, sets entry `xᵢ` of `m` to `2 + idx + i` and adds bit `xᵢ` to `mask`;
returns the updated map and mask. -/
def fillOverlapMap (lst : List ℕ) (idx : ℕ) (m : Vec16 ℕ) (mask : ℕ) : Vec16 ℕ × ℕ :=
  match lst with
  | [] => (m, mask)
  | x :: xs => fillOverlapMap xs (idx + 1) (m.set x (2 + idx)) (kOr mask (kShl 1 x))

/-- Assigns the consecutive values `nxt, nxt + 1, …` in `m` to the indices among `x, …, x + rem - 1`
that are not in `mask`. -/
def fillPrivateMap (x rem nxt mask : ℕ) (m : Vec16 ℕ) : Vec16 ℕ :=
  match rem with
  | 0 => m
  | r + 1 =>
    if kTestBit mask x then fillPrivateMap (x + 1) r nxt mask m
    else fillPrivateMap (x + 1) r (nxt + 1) mask (m.set x nxt)

/-- Pins the colour-`3` neighbourhood of `root` to a template: for each template vertex `x < 16`,
edge `root (mp.get x)` gets colour `3`, and for `x < x2 < 16`, edge `(mp.get x) (mp.get x2)` gets
the template colour `tmplCol isU x x2`. -/
def pinTemplateEdges (isU : Bool) (root : ℕ) (mp : Vec16 ℕ) (d0 : Dom4) : Dom4 :=
  let rec /-- Pins the edges for the template vertices `x, …, x + remX - 1`. -/
    loopX (x remX : ℕ) (d : Dom4) : Dom4 :=
    match remX with
    | 0 => d
    | rX + 1 =>
      let ux := mp.get x
      let d1 := d.pinEdge root ux 3
      let rec /-- Pins the template edges from `x` to `x2, …, x2 + remY - 1`. -/
        loopY (x2 remY : ℕ) (dy : Dom4) : Dom4 :=
        match remY with
        | 0 => dy
        | rY + 1 =>
          loopY (x2 + 1) rY (dy.pinEdge ux (mp.get x2) (tmplCol isU x x2))
      loopX (x + 1) rX (loopY (x + 1) (16 - (x + 1)) d1)
  loopX 0 16 d0

/-- Removes colour `3` from the edges from `root` to the vertices `start, …, start + rem - 1`. -/
def clearNonNbrRange (root start rem : ℕ) (d : Dom4) : Dom4 :=
  match rem with
  | 0 => d
  | r + 1 => clearNonNbrRange root (start + 1) r (d.clearEdge 3 root start)

/-- The initial domain of model `m` on `V = 34 - m.k` vertices. Roots `0` and `1` are joined by an
edge of colour `2`; vertices `2, …, m.k + 1` are common colour-`3` neighbours of both roots
(template vertices `m.au` and `m.av`), vertices `m.k + 2, …, 17` are the other colour-`3` neighbours
of root `0`, and vertices `18, …, V - 1` those of root `1`. Each root's colour-`3` neighbourhood is
pinned to its template (`m.iu`, `m.iv`), and colour `3` is removed from the edges from each root to
the colour-`3` neighbours of the other root that are not common neighbours. -/
def initModelDom (m : ModelSpec) : Dom4 :=
  let V := 34 - m.k
  let d0 := (Dom4.allDom V).pinEdge 0 1 2
  let (mu0, iau) := fillOverlapMap m.au 0 (Vec16.replicate 0) 0
  let (mv0, iav) := fillOverlapMap m.av 0 (Vec16.replicate 0) 0
  let mu := fillPrivateMap 0 16 (2 + m.k) iau mu0
  let mv := fillPrivateMap 0 16 18 iav mv0
  let d1 := pinTemplateEdges (m.iu == 1) 0 mu d0
  let d2 := pinTemplateEdges (m.iv == 1) 1 mv d1
  let d3 := clearNonNbrRange 0 18 (V - 18) d2
  clearNonNbrRange 1 (2 + m.k) (16 - m.k) d3

/-! `initModelDom` hands each intermediate `Dom4` to the next loop step unevaluated, so kernel
evaluation of a single model builds a chain of about 750 pending `Dom4.clearEdge` calls and fails
with deep recursion. `initModelDomStrict` computes the same domain but forces it with
`Dom4.withDom4` after every template row and every `clearEdge` of the non-neighbour ranges;
`initModelDomStrict_eq` proves it equal to `initModelDom`. -/

/-- Pins the template edges from template vertex `x` (model vertex `ux`) to the template vertices
`x2, …, x2 + remY - 1`: the loop `pinTemplateEdges.loopX.loopY` as a top-level definition
(`pinTemplateRow_eq`). -/
def pinTemplateRow (isU : Bool) (mp : Vec16 ℕ) (x ux x2 remY : ℕ) (dy : Dom4) : Dom4 :=
  match remY with
  | 0 => dy
  | rY + 1 =>
    pinTemplateRow isU mp x ux (x2 + 1) rY (dy.pinEdge ux (mp.get x2) (tmplCol isU x x2))

/-- `pinTemplateEdges.loopX`, with the domain forced by `Dom4.withDom4` after each template row
(`pinTemplateEdgesStrict_eq_loopX`). -/
def pinTemplateEdgesStrict (isU : Bool) (root : ℕ) (mp : Vec16 ℕ) (x remX : ℕ)
    (d : Dom4) : Dom4 :=
  match remX with
  | 0 => d
  | rX + 1 =>
    let ux := mp.get x
    let d1 := d.pinEdge root ux 3
    Dom4.withDom4 (pinTemplateRow isU mp x ux (x + 1) (16 - (x + 1)) d1)
      (pinTemplateEdgesStrict isU root mp (x + 1) rX)

/-- `clearNonNbrRange`, with the domain forced by `Dom4.withDom4` after each `clearEdge`
(`clearNonNbrRangeStrict_eq`). -/
def clearNonNbrRangeStrict (root start rem : ℕ) (d : Dom4) : Dom4 :=
  match rem with
  | 0 => d
  | r + 1 => Dom4.withDom4 (d.clearEdge 3 root start) (clearNonNbrRangeStrict root (start + 1) r)

/-- `initModelDom m`, computed with the domain forced after every step
(`initModelDomStrict_eq`); `checkModelList` evaluates this form. -/
def initModelDomStrict (m : ModelSpec) : Dom4 :=
  let V := 34 - m.k
  let d0 := (Dom4.allDom V).pinEdge 0 1 2
  let (mu0, iau) := fillOverlapMap m.au 0 (Vec16.replicate 0) 0
  let (mv0, iav) := fillOverlapMap m.av 0 (Vec16.replicate 0) 0
  let mu := fillPrivateMap 0 16 (2 + m.k) iau mu0
  let mv := fillPrivateMap 0 16 18 iav mv0
  Dom4.withDom4 d0 fun d0 =>
  Dom4.withDom4 (pinTemplateEdgesStrict (m.iu == 1) 0 mu 0 16 d0) fun d1 =>
  Dom4.withDom4 (pinTemplateEdgesStrict (m.iv == 1) 1 mv 0 16 d1) fun d2 =>
  Dom4.withDom4 (clearNonNbrRangeStrict 0 18 (V - 18) d2) fun d3 =>
  clearNonNbrRangeStrict 1 (2 + m.k) (16 - m.k) d3

/-- `pinTemplateRow` is the inner loop of `pinTemplateEdges`. -/
theorem pinTemplateRow_eq (isU : Bool) (mp : Vec16 ℕ) (x ux : ℕ) :
    ∀ (x2 remY : ℕ) (dy : Dom4),
      pinTemplateRow isU mp x ux x2 remY dy =
        pinTemplateEdges.loopX.loopY isU mp x ux x2 remY dy := by
  intro x2 remY
  induction remY generalizing x2 with
  | zero => intro dy; simp only [pinTemplateRow, pinTemplateEdges.loopX.loopY]
  | succ rY ih => intro dy; simp only [pinTemplateRow, pinTemplateEdges.loopX.loopY, ih]

/-- `pinTemplateEdgesStrict` is the outer loop of `pinTemplateEdges`. -/
theorem pinTemplateEdgesStrict_eq_loopX (isU : Bool) (root : ℕ) (mp : Vec16 ℕ) :
    ∀ (x remX : ℕ) (d : Dom4),
      pinTemplateEdgesStrict isU root mp x remX d = pinTemplateEdges.loopX isU root mp x remX d := by
  intro x remX
  induction remX generalizing x with
  | zero => intro d; simp only [pinTemplateEdgesStrict, pinTemplateEdges.loopX]
  | succ rX ih =>
    intro d
    simp only [pinTemplateEdgesStrict, pinTemplateEdges.loopX, Dom4.withDom4_eq, ih,
      pinTemplateRow_eq]

/-- From template vertex `0`, `pinTemplateEdgesStrict` is `pinTemplateEdges`. -/
theorem pinTemplateEdgesStrict_eq (isU : Bool) (root : ℕ) (mp : Vec16 ℕ) (d0 : Dom4) :
    pinTemplateEdgesStrict isU root mp 0 16 d0 = pinTemplateEdges isU root mp d0 := by
  rw [pinTemplateEdgesStrict_eq_loopX, pinTemplateEdges]

/-- `clearNonNbrRangeStrict` is `clearNonNbrRange`. -/
theorem clearNonNbrRangeStrict_eq (root : ℕ) :
    ∀ (start rem : ℕ) (d : Dom4),
      clearNonNbrRangeStrict root start rem d = clearNonNbrRange root start rem d := by
  intro start rem
  induction rem generalizing start with
  | zero => intro d; simp only [clearNonNbrRangeStrict, clearNonNbrRange]
  | succ r ih =>
    intro d
    simp only [clearNonNbrRangeStrict, clearNonNbrRange, Dom4.withDom4_eq, ih]

/-- `initModelDomStrict m` is `initModelDom m`. -/
theorem initModelDomStrict_eq (m : ModelSpec) : initModelDomStrict m = initModelDom m := by
  simp only [initModelDomStrict, initModelDom, Dom4.withDom4_eq, pinTemplateEdgesStrict_eq,
    clearNonNbrRangeStrict_eq]

/-- Checks each model of `ms` with the refutation tree at the same position of `ts` (`checkHTree`
from `initModelDom`); the two lists must have equal length. -/
def checkModelList : List ModelSpec → List HTree → Bool
  | [], [] => true
  | m :: ms, t :: ts =>
    Dom4.withDom4 (initModelDomStrict m) (fun d => checkHTree d t) && checkModelList ms ts
  | _, _ => false

/-- `checkModelList` is preserved by appending lists of models and of trees. -/
theorem checkModelList_append :
    ∀ (ms1 ms2 : List ModelSpec) (ts1 ts2 : List HTree),
      checkModelList ms1 ts1 = true →
      checkModelList ms2 ts2 = true →
      checkModelList (ms1 ++ ms2) (ts1 ++ ts2) = true
  | [], _, [], _, _, h2 => h2
  | _ :: _, _, [], _, h1, _ => by simp [checkModelList] at h1
  | [], _, _ :: _, _, h1, _ => by simp [checkModelList] at h1
  | _ :: ms1, ms2, _ :: ts1, ts2, h1, h2 => by
    simp only [List.cons_append, checkModelList, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkModelList_append ms1 ms2 ts1 ts2 h1.2 h2⟩

/-- If lists of trees accepted for `ms1` and for `ms2` exist, a list accepted for `ms1 ++ ms2`
exists. -/
theorem checkModelList_exists_append {ms1 ms2 : List ModelSpec}
    (h1 : ∃ ts1, checkModelList ms1 ts1 = true)
    (h2 : ∃ ts2, checkModelList ms2 ts2 = true) :
    ∃ ts, checkModelList (ms1 ++ ms2) ts = true := by
  obtain ⟨ts1, hts1⟩ := h1
  obtain ⟨ts2, hts2⟩ := h2
  exact ⟨ts1 ++ ts2, checkModelList_append ms1 ms2 ts1 ts2 hts1 hts2⟩

end ClassicalSchur.TriangleRamseyFour62
