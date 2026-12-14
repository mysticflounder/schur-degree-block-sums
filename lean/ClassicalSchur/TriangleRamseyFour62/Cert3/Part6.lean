/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Models
public import ClassicalSchur.TriangleRamseyFour62.Split

@[expose] public section

/-!
# Mode-1 refutation certificates, shard 3, part 6 (chunks 15 to 16, 63 models, 399 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c15_g0_ok :
    ∃ ts, checkModelList modelsShard3_c15_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b207)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b207)))),
    (.triStar 7 2 (.triStar 2 1 (.triStar 8 0 (.failExc10 3 1 6 0x61334c102 (.failContra10 3 2 7 0x165543cb285))))),
    (.triStar 4 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b207))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g1_ok :
    ∃ ts, checkModelList modelsShard3_c15_g1 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c6 (.failContra10 2 1 6 0x59538b143)))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b207)))),
    (.triStar 6 0 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd1c6 (.failContra10 2 1 6 0x5952ca205)))),
    (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b206))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g2_ok :
    ∃ ts, checkModelList modelsShard3_c15_g2 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 5 1 (.triStar 8 1 (.failExc10 2 0 8 0x49350f24d2c7 (.failContra10 2 1 6 0x58e206143))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g3_ok :
    ∃ ts, checkModelList modelsShard3_c15_g3 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 6 0x4893cd2c7 (.failContra10 2 1 6 0x58e206143))))),
    (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 5 1 (.triStar 8 1 (.failExc10 2 0 8 0x4944cf24d2c7 (.failContra10 2 1 6 0x58e206143))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g4_ok :
    ∃ ts, checkModelList modelsShard3_c15_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.triStar 7 1 (.triStar 8 1 (.triStar 7 2 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x54b50c206))))))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.failExc10 2 0 8 0x49350f24d2c7 (.failContra10 2 1 6 0x5d638a206))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 0 8 0x49351124e2c8 (.failContra10 2 2 6 0x69940f144)))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g5_ok :
    ∃ ts, checkModelList modelsShard3_c15_g5 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 0 (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 9 0x1961759140f34e))))))),
    (.triStar 8 1 (.failExc10 2 0 6 0x512289103 (.failContra10 2 1 6 0x54c207185))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x59538b203)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 5 0 (.triStar 3 0 (.triStar 8 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 9 0x195d661140e34f))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g6_ok :
    ∃ ts, checkModelList modelsShard3_c15_g6 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 1 (.triStar 6 1 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 8 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 22 0 8 0x65760f44e356 (.erase10 2 2 13 23 0 6 0x61744e58d (.erase10 2 2 13 24 3 8 0x4113995d858d (.erase10 2 2 13 26 1 6 0x45a5ce58d (.erase10 2 2 13 26 3 4 0x69858d (.triStar 26 0 (.erase10 2 2 14 23 0 7 0x176113da38d (.erase10 2 2 14 24 1 5 0x185d638d (.erase10 2 2 15 22 0 6 0x5d158f38d (.erase10 2 2 16 22 0 4 0x59038d (.erase10 2 2 16 22 1 6 0x59140f38d (.erase10 2 2 17 22 1 4 0x59140d (.failExc10 3 0 5 0x18591382 (.failContra10 3 1 6 0x55234c247)))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 7 0 (.triStar 6 0 (.failExc10 2 1 6 0x59538b203 (.failContra10 2 2 7 0x1961744c284))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 22 0 10 0x6995985d140f34e (.erase10 2 2 13 23 0 8 0x5996103ce357 (.erase10 2 2 13 24 1 7 0x165d844f38d (.erase10 2 2 13 24 3 8 0x6565d140f60d (.triStar 24 0 (.erase10 2 2 13 25 3 7 0x166573d038d (.erase10 2 2 14 22 0 6 0x41961638d (.erase10 2 2 14 25 1 5 0x195d638d (.erase10 2 2 15 22 1 5 0x173d638d (.erase10 2 2 15 22 3 6 0x41858f38d (.erase10 2 2 17 22 3 4 0x5913cd (.erase10 2 2 17 25 0 4 0x65644e (.erase10 2 2 17 25 3 4 0x65138d (.triStar 17 1 (.failExc10 3 0 6 0x65038c1c2 (.failContra10 3 1 6 0x69344a144))))))))))))))))))))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 6 0x65738d44f)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c15_g7_ok :
    ∃ ts, checkModelList modelsShard3_c15_g7 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x5d538a206)))),
    (.triStar 5 0 (.triStar 8 0 (.failExc10 2 1 6 0x59530a1c3 (.failContra10 2 2 6 0x6583cb184)))),
    (.triStar 2 2 (.triStar 6 1 (.triStar 8 1 (.triStar 5 0 (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 22 0 8 0x6585d044e58d (.erase10 2 2 13 24 3 8 0x65760f39140d (.erase10 2 2 13 26 1 7 0x1759a40f38d (.erase10 2 2 13 26 3 4 0x69858d (.triStar 26 0 (.erase10 2 2 14 23 0 7 0x1859741138d (.erase10 2 2 14 24 1 5 0x185d638d (.erase10 2 2 15 22 0 6 0x5d158f38d (.erase10 2 2 16 22 0 4 0x59038d (.erase10 2 2 16 22 1 6 0x59140f38d (.erase10 2 2 17 22 1 4 0x59140d (.failExc10 3 0 5 0x18591382 (.failContra10 3 1 7 0x1254d289307)))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c15` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c15_ok :
    ∃ ts, checkModelList modelsShard3_c15 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c15_g0_ok) certsShard3_c15_g1_ok) certsShard3_c15_g2_ok) certsShard3_c15_g3_ok) certsShard3_c15_g4_ok) certsShard3_c15_g5_ok) certsShard3_c15_g6_ok) certsShard3_c15_g7_ok

private theorem certsShard3_c16_g0_ok :
    ∃ ts, checkModelList modelsShard3_c16_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 7 1 (.triStar 8 1 (.triStar 2 0 (.triStar 3 0 (.triStar 6 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 6 0x54c207185 (.erase10 2 2 13 23 0 8 0x6166503ce357 (.erase10 2 2 13 24 1 7 0x1661740f38d (.erase10 2 2 13 24 3 8 0x6585d140f38d (.erase10 2 2 13 25 3 7 0x166573d038d (.erase10 2 2 14 22 0 6 0x41961638d (.erase10 2 2 14 25 1 5 0x195d638d (.erase10 2 2 15 22 1 5 0x173d638d (.erase10 2 2 15 22 3 6 0x41858f38d (.erase10 2 2 17 22 3 4 0x5913cd (.erase10 2 2 17 25 0 4 0x65644e (.erase10 2 2 17 25 3 4 0x65138d (.triStar 17 1 (.failExc10 3 0 6 0x65038c1c2 (.failContra10 3 1 6 0x5132ca185))))))))))))))))))))))),
    (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x59538a206)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x51344e205 (.failContra10 2 1 6 0x59530a1c3)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x54c207185)))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g1_ok :
    ∃ ts, checkModelList modelsShard3_c16_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x54c207185))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 1 6 0x59538a206 (.failContra10 2 2 7 0x185da40c2c3))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x51344e205 (.failContra10 2 1 7 0x1859534b287))))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 6 2 (.triStar 4 1 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 7 0x1354e309407 (.failContra10 2 1 5 0x175912c3))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g2_ok :
    ∃ ts, checkModelList modelsShard3_c16_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.triStar 8 2 (.failExc10 2 0 7 0x154d2250387 (.failContra10 2 1 6 0x5d644b143))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.triStar 8 1 (.triStar 4 1 (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 1 7 0x185d140f38d (.erase10 2 2 13 23 3 8 0x5985d140f38d (.erase10 2 2 13 24 3 8 0x3903d95985cd (.erase10 2 2 13 25 1 8 0x5986513903cd (.erase10 2 2 13 25 3 8 0x59a64f44e5cd (.erase10 2 2 14 22 1 4 0x64e58d (.erase10 2 2 14 22 3 6 0x5993d038d (.erase10 2 2 14 25 3 6 0x64f45038d (.erase10 2 2 15 22 3 5 0x193d638d (.erase10 2 2 15 23 0 5 0x1758f38d (.erase10 2 2 15 23 3 4 0x5d63cd (.triStar 23 1 (.failExc10 3 0 5 0x143563c2 (.failContra10 3 1 6 0x5523091c4))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.triStar 6 1 (.triStar 5 0 (.triStar 3 1 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 0 8 0x61664f40e5cd (.erase10 2 2 13 23 3 8 0x6165d140f38d (.triStar 23 1 (.erase10 2 2 13 24 3 7 0x185d140f38d (.failExc10 3 0 5 0x133cd602 (.failContra10 3 1 6 0x5d538c1c6)))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.triStar 6 0 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 9 0x165d865134f390))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g3_ok :
    ∃ ts, checkModelList modelsShard3_c16_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 8 2 (.triStar 3 1 (.triStar 6 1 (.failExc10 2 0 9 0x164d45493cb28d (.failContra10 2 1 6 0x61738c1c6)))))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b207)))),
    (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b207)))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b207))))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g4_ok :
    ∃ ts, checkModelList modelsShard3_c16_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 2 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x50b54c207))))))),
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 7 0x1251324f346 (.failContra10 2 1 6 0x5d630a1c3)))),
    (.triStar 4 2 (.triStar 8 2 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 5 0x1448d2c6 (.failContra10 2 1 6 0x61730a1c3)))))),
    (.triStar 6 2 (.triStar 4 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b207))))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g5_ok :
    ∃ ts, checkModelList modelsShard3_c16_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b207)))),
    (.triStar 8 1 (.triStar 7 1 (.triStar 3 2 (.failExc10 2 0 7 0x1251324f346 (.failContra10 2 2 6 0x699450103))))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g6_ok :
    ∃ ts, checkModelList modelsShard3_c16_g6 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251524f347 (.failContra10 2 1 6 0x5d630a183)))),
    (.triStar 8 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 4 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c16_g7_ok :
    ∃ ts, checkModelList modelsShard3_c16_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251524f347 (.failContra10 2 1 6 0x5d638c185))))),
    (.triStar 8 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c16` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c16_ok :
    ∃ ts, checkModelList modelsShard3_c16 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c16_g0_ok) certsShard3_c16_g1_ok) certsShard3_c16_g2_ok) certsShard3_c16_g3_ok) certsShard3_c16_g4_ok) certsShard3_c16_g5_ok) certsShard3_c16_g6_ok) certsShard3_c16_g7_ok

end ClassicalSchur.TriangleRamseyFour62
