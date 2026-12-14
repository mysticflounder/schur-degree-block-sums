/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part0
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part1
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part2
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part3
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part4
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part5
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part6
public import ClassicalSchur.TriangleRamseyFour62.Cert2.Part7

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 2 (425 models, 9482 `HTree` nodes)

`certsShard2_valid` combines the theorems `certsShard2_cK_ok` of the 8 modules
`Cert2/Part0.lean`, …, `Cert2/Part7.lean`, one for each chunk `modelsShard2_cK`.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard2` is refuted: some list of trees is accepted by `checkModelList`. -/
theorem certsShard2_valid :
    ∃ ts, checkModelList modelsShard2 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c0_ok) certsShard2_c1_ok) certsShard2_c2_ok) certsShard2_c3_ok) certsShard2_c4_ok) certsShard2_c5_ok) certsShard2_c6_ok) certsShard2_c7_ok) certsShard2_c8_ok) certsShard2_c9_ok) certsShard2_c10_ok) certsShard2_c11_ok) certsShard2_c12_ok) certsShard2_c13_ok) certsShard2_c14_ok) certsShard2_c15_ok) certsShard2_c16_ok) certsShard2_c17_ok) certsShard2_c18_ok

end ClassicalSchur.TriangleRamseyFour62
