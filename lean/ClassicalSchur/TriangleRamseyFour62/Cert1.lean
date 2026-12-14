/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Cert1.Part0
public import ClassicalSchur.TriangleRamseyFour62.Cert1.Part1
public import ClassicalSchur.TriangleRamseyFour62.Cert1.Part2
public import ClassicalSchur.TriangleRamseyFour62.Cert1.Part3

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 1 (114 models, 6454 `HTree` nodes)

`certsShard1_valid` combines the theorems `certsShard1_cK_ok` of the 4 modules
`Cert1/Part0.lean`, …, `Cert1/Part3.lean`, one for each chunk `modelsShard1_cK`.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard1` is refuted: some list of trees is accepted by `checkModelList`. -/
theorem certsShard1_valid :
    ∃ ts, checkModelList modelsShard1 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard1_c0_ok) certsShard1_c1_ok) certsShard1_c2_ok) certsShard1_c3_ok) certsShard1_c4_ok) certsShard1_c5_ok) certsShard1_c6_ok

end ClassicalSchur.TriangleRamseyFour62
