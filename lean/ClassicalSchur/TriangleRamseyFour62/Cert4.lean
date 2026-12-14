/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part0
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part1
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part2
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part3
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part4
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part5
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part6
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part7
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part8
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part9
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part10
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part11
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part12
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part13
public import ClassicalSchur.TriangleRamseyFour62.Cert4.Part14

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 4 (841 models, 10587 `HTree` nodes)

`certsShard4_valid` combines the theorems `certsShard4_cK_ok` of the 15 modules
`Cert4/Part0.lean`, …, `Cert4/Part14.lean`, one for each chunk `modelsShard4_cK`.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard4` is refuted: some list of trees is accepted by `checkModelList`. -/
theorem certsShard4_valid :
    ∃ ts, checkModelList modelsShard4 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c0_ok) certsShard4_c1_ok) certsShard4_c2_ok) certsShard4_c3_ok) certsShard4_c4_ok) certsShard4_c5_ok) certsShard4_c6_ok) certsShard4_c7_ok) certsShard4_c8_ok) certsShard4_c9_ok) certsShard4_c10_ok) certsShard4_c11_ok) certsShard4_c12_ok) certsShard4_c13_ok) certsShard4_c14_ok) certsShard4_c15_ok) certsShard4_c16_ok) certsShard4_c17_ok) certsShard4_c18_ok) certsShard4_c19_ok) certsShard4_c20_ok) certsShard4_c21_ok) certsShard4_c22_ok) certsShard4_c23_ok) certsShard4_c24_ok) certsShard4_c25_ok) certsShard4_c26_ok) certsShard4_c27_ok) certsShard4_c28_ok) certsShard4_c29_ok) certsShard4_c30_ok) certsShard4_c31_ok) certsShard4_c32_ok) certsShard4_c33_ok) certsShard4_c34_ok) certsShard4_c35_ok) certsShard4_c36_ok) certsShard4_c37_ok) certsShard4_c38_ok

end ClassicalSchur.TriangleRamseyFour62
