/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part0
public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part1
public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part2
public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part3
public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part4
public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part5
public import ClassicalSchur.TriangleRamseyFour62.Cert0.Part6

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 0 (325 models, 12564 `HTree` nodes)

`certsShard0_valid` combines the theorems `certsShard0_cK_ok` of the 7 modules
`Cert0/Part0.lean`, …, `Cert0/Part6.lean`, one for each chunk `modelsShard0_cK`.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Every model of `modelsShard0` is refuted: some list of trees is accepted by `checkModelList`. -/
theorem certsShard0_valid :
    ∃ ts, checkModelList modelsShard0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c0_ok) certsShard0_c1_ok) certsShard0_c2_ok) certsShard0_c3_ok) certsShard0_c4_ok) certsShard0_c5_ok) certsShard0_c6_ok) certsShard0_c7_ok) certsShard0_c8_ok) certsShard0_c9_ok) certsShard0_c10_ok) certsShard0_c11_ok) certsShard0_c12_ok) certsShard0_c13_ok) certsShard0_c14_ok) certsShard0_c15_ok) certsShard0_c16_ok) certsShard0_c17_ok) certsShard0_c18_ok) certsShard0_c19_ok) certsShard0_c20_ok) certsShard0_c21_ok) certsShard0_c22_ok) certsShard0_c23_ok) certsShard0_c24_ok) certsShard0_c25_ok) certsShard0_c26_ok) certsShard0_c27_ok) certsShard0_c28_ok) certsShard0_c29_ok) certsShard0_c30_ok) certsShard0_c31_ok) certsShard0_c32_ok) certsShard0_c33_ok

end ClassicalSchur.TriangleRamseyFour62
