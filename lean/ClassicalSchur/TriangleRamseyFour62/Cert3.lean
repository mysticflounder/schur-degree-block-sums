/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part0
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part1
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part2
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part3
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part4
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part5
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part6
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part7
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part8
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part9
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part10
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part11
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part12
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part13
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part14
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part15
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part16
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part17
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part18
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part19
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part20
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part21
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part22
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part23
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part24
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part25
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part26
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part27
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part28
public import ClassicalSchur.TriangleRamseyFour62.Cert3.Part29

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 3 (1929 models, 9498 `HTree` nodes)

`certsShard3_valid` combines the theorems `certsShard3_cK_ok` of the 30 modules
`Cert3/Part0.lean`, …, `Cert3/Part29.lean`, one for each chunk `modelsShard3_cK`.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard3` is refuted: some list of trees is accepted by `checkModelList`. -/
theorem certsShard3_valid :
    ∃ ts, checkModelList modelsShard3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c0_ok) certsShard3_c1_ok) certsShard3_c2_ok) certsShard3_c3_ok) certsShard3_c4_ok) certsShard3_c5_ok) certsShard3_c6_ok) certsShard3_c7_ok) certsShard3_c8_ok) certsShard3_c9_ok) certsShard3_c10_ok) certsShard3_c11_ok) certsShard3_c12_ok) certsShard3_c13_ok) certsShard3_c14_ok) certsShard3_c15_ok) certsShard3_c16_ok) certsShard3_c17_ok) certsShard3_c18_ok) certsShard3_c19_ok) certsShard3_c20_ok) certsShard3_c21_ok) certsShard3_c22_ok) certsShard3_c23_ok) certsShard3_c24_ok) certsShard3_c25_ok) certsShard3_c26_ok) certsShard3_c27_ok) certsShard3_c28_ok) certsShard3_c29_ok) certsShard3_c30_ok) certsShard3_c31_ok) certsShard3_c32_ok) certsShard3_c33_ok) certsShard3_c34_ok) certsShard3_c35_ok) certsShard3_c36_ok) certsShard3_c37_ok) certsShard3_c38_ok) certsShard3_c39_ok) certsShard3_c40_ok) certsShard3_c41_ok) certsShard3_c42_ok) certsShard3_c43_ok) certsShard3_c44_ok) certsShard3_c45_ok) certsShard3_c46_ok) certsShard3_c47_ok) certsShard3_c48_ok) certsShard3_c49_ok) certsShard3_c50_ok) certsShard3_c51_ok) certsShard3_c52_ok) certsShard3_c53_ok) certsShard3_c54_ok) certsShard3_c55_ok) certsShard3_c56_ok) certsShard3_c57_ok) certsShard3_c58_ok) certsShard3_c59_ok) certsShard3_c60_ok) certsShard3_c61_ok) certsShard3_c62_ok) certsShard3_c63_ok

end ClassicalSchur.TriangleRamseyFour62
