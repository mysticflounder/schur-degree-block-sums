/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.Basic
public import ClassicalSchur.Ramsey
public import ClassicalSchur.Lift
public import ClassicalSchur.Values
public import ClassicalSchur.TriangleRamseyFour62

/-!
# Classical Schur numbers: the Eliahou–Revuelta number `L(n)`

`L(4) = 16` and `49 ≤ L(5) ≤ 61` follow from `ClassicalSchur.erL_four`,
the lower bound in `ClassicalSchur.erL_five_bounds` and
`ClassicalSchur.erL_five_le_61`. The mathematics is in A. McKenna, *The
Schur degree of block sums: `L(4) = 16` and `L(5) ≥ 49`* (2026), which the
modules of this library cite as "the paper".
-/

public section

namespace ClassicalSchur

/-- The full interval in Theorem 1.2, including the four-colour Ramsey bound. -/
theorem erL_five_bounds_61 : 49 ≤ erL 5 ∧ erL 5 ≤ 61 :=
  ⟨erL_five_bounds.1, erL_five_le_61⟩

end ClassicalSchur
