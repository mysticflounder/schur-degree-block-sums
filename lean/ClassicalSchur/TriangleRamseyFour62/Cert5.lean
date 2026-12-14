/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part0
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part1
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part2
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part3
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part4
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part5
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part6
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part7
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part8
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part9
public import ClassicalSchur.TriangleRamseyFour62.Cert5.Part10

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 5 (514 models, 8411 `HTree` nodes)

`certsShard5_valid` combines the theorems `certsShard5_cK_ok` of the 11 modules
`Cert5/Part0.lean`, …, `Cert5/Part10.lean`, one for each chunk `modelsShard5_cK`.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard5` is refuted: some list of trees is accepted by `checkModelList`. -/
theorem certsShard5_valid :
    ∃ ts, checkModelList modelsShard5 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c0_ok) certsShard5_c1_ok) certsShard5_c2_ok) certsShard5_c3_ok) certsShard5_c4_ok) certsShard5_c5_ok) certsShard5_c6_ok) certsShard5_c7_ok) certsShard5_c8_ok) certsShard5_c9_ok) certsShard5_c10_ok) certsShard5_c11_ok) certsShard5_c12_ok) certsShard5_c13_ok) certsShard5_c14_ok) certsShard5_c15_ok) certsShard5_c16_ok) certsShard5_c17_ok) certsShard5_c18_ok) certsShard5_c19_ok

end ClassicalSchur.TriangleRamseyFour62
