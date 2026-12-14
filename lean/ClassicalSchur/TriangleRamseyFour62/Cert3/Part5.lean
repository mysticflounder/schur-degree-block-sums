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
# Mode-1 refutation certificates, shard 3, part 5 (chunks 13 to 14, 61 models, 394 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c13_g0_ok :
    ∃ ts, checkModelList modelsShard3_c13_g0 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207))),
    (.triStar 4 1 (.triStar 4 0 (.failExc10 3 0 6 0x59334a1c2 (.failContra10 3 1 6 0x5d438b206))))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g1_ok :
    ∃ ts, checkModelList modelsShard3_c13_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 1 (.triStar 8 1 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 8 0x65759138d40f))))))))),
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207)))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g2_ok :
    ∃ ts, checkModelList modelsShard3_c13_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55330a207))),
    (.triStar 3 0 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251324f347 (.failContra10 2 1 6 0x5d638b206))))),
    (.triStar 7 2 (.triStar 8 2 (.triStar 3 1 (.triStar 6 2 (.triStar 5 2 (.triStar 6 1 (.failExc10 2 0 6 0x4893cd287 (.failContra10 2 1 5 0x1758e2c3)))))))),
    (.triStar 4 0 (.triStar 6 0 (.triStar 7 0 (.triStar 3 0 (.triStar 5 0 (.triStar 3 1 (.triStar 4 2 (.triStar 7 1 (.triStar 4 1 (.triStar 6 1 (.failExc10 2 1 7 0x1349530a248 (.failContra10 2 2 9 0x195985d140f38d))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g3_ok :
    ∃ ts, checkModelList modelsShard3_c13_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 9 0x195985d140f34e)))))))),
    (.triStar 6 0 (.triStar 8 1 (.triStar 4 0 (.triStar 5 0 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 9 0x196165d140f38d)))))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 6 0 (.triStar 7 1 (.triStar 8 0 (.triStar 4 0 (.triStar 3 0 (.triStar 7 0 (.triStar 8 1 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 3 7 0x1661744f38d (.erase10 2 2 13 24 1 8 0x40f3995985cd (.erase10 2 2 13 26 0 7 0x166913983cd (.erase10 2 2 14 22 3 5 0x1a58f38d (.erase10 2 2 15 22 1 5 0x173d638d (.erase10 2 2 15 23 0 5 0x1758f38d (.erase10 2 2 16 23 1 5 0x1759038d (.erase10 2 2 16 23 3 4 0x5d03cd (.triStar 23 0 (.failExc10 3 0 5 0x1858f342 (.failContra10 3 2 7 0x1549140c245))))))))))))))))))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 4 0 (.triStar 8 1 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 0 8 0x6585903ce5cd (.erase10 2 2 13 24 1 7 0x1661740f38d (.erase10 2 2 13 26 0 7 0x166983913cd (.erase10 2 2 14 22 0 8 0x40f6585d638d (.erase10 2 2 14 26 1 5 0xf69638d (.erase10 2 2 14 26 3 5 0xf69638d (.triStar 26 0 (.erase10 2 2 15 22 1 5 0x173d638d (.failExc10 3 0 5 0x1858f342 (.failContra10 3 1 7 0x1348b28e246)))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g4_ok :
    ∃ ts, checkModelList modelsShard3_c13_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 3 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 22 0 8 0x6195d140e356 (.erase10 2 2 13 24 1 7 0x1960f39140d (.erase10 2 2 13 24 3 8 0x65760f39140d (.erase10 2 2 14 23 0 7 0x185d641138d (.erase10 2 2 14 24 1 5 0x185d638d (.erase10 2 2 15 22 0 6 0x5d158f38d (.erase10 2 2 16 22 1 6 0x59140f38d (.erase10 2 2 17 22 1 4 0x59140d (.failExc10 3 0 5 0x18591382 (.failContra10 3 1 6 0x4d2309204))))))))))))))))))),
    (.triStar 8 2 (.triStar 4 1 (.triStar 6 2 (.failExc10 3 0 7 0x12657251387 (.failContra10 3 1 6 0x61334c102))))),
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x5132ca207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x5132ca207)))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g5_ok :
    ∃ ts, checkModelList modelsShard3_c13_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x5132ca207))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 8 1 (.triStar 5 0 (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 9 0x165d961135038f)))))))),
    (.triStar 3 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x5532ca207))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251524f348 (.failContra10 2 1 6 0x5d638b1c6)))))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g6_ok :
    ∃ ts, checkModelList modelsShard3_c13_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 7 2 (.triStar 3 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b206))))
  ], by decide +kernel⟩

private theorem certsShard3_c13_g7_ok :
    ∃ ts, checkModelList modelsShard3_c13_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x5952ca1c3))),
    (.triStar 3 2 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59538b1c5))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c13` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c13_ok :
    ∃ ts, checkModelList modelsShard3_c13 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c13_g0_ok) certsShard3_c13_g1_ok) certsShard3_c13_g2_ok) certsShard3_c13_g3_ok) certsShard3_c13_g4_ok) certsShard3_c13_g5_ok) certsShard3_c13_g6_ok) certsShard3_c13_g7_ok

private theorem certsShard3_c14_g0_ok :
    ∃ ts, checkModelList modelsShard3_c14_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b206)))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 8 0 (.failExc10 2 1 6 0x59538b1c5 (.failContra10 2 2 7 0x1961744c284))))),
    (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x12513251386 (.failContra10 2 1 6 0x5d630a203))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 5 0 (.triStar 7 0 (.triStar 6 0 (.triStar 4 1 (.triStar 4 0 (.triStar 3 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 1 7 0x185d140f38d (.erase10 2 2 13 23 3 8 0x5985d140f38d (.erase10 2 2 13 24 3 8 0x3903d95985cd (.erase10 2 2 13 25 1 8 0x5996113903cd (.erase10 2 2 13 25 3 8 0x65668f44e5cd (.erase10 2 2 14 22 1 4 0x64e58d (.erase10 2 2 14 22 3 6 0x5993d038d (.erase10 2 2 15 22 3 7 0x1759140f38d (.erase10 2 2 15 23 0 5 0x1758f38d (.erase10 2 2 15 23 3 4 0x5d63cd (.triStar 23 1 (.failExc10 3 0 5 0x143cd582 (.failContra10 3 1 6 0x5d2389204))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g1_ok :
    ∃ ts, checkModelList modelsShard3_c14_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 6 1 (.triStar 5 0 (.triStar 4 1 (.triStar 4 0 (.triStar 7 1 (.triStar 6 0 (.triStar 3 1 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 0 8 0x61664f40e5cd (.erase10 2 2 13 23 3 8 0x6165d140f38d (.triStar 23 1 (.erase10 2 2 13 24 3 7 0x185d140f38d (.failExc10 3 0 5 0x133cd602 (.failContra10 3 1 6 0x5ce207184)))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 8 1 (.triStar 3 1 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 9 0x176985903ce351)))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 9 0x176585913ce350)))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 3 0 (.triStar 5 0 (.triStar 6 2 (.triStar 7 1 (.triStar 8 1 (.triStar 6 0 (.triStar 4 1 (.triStar 2 0 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 22 0 9 0xe3d0358697599 (.erase10 2 2 13 22 1 9 0x1765858f39140d (.erase10 2 2 13 24 3 8 0x5d960f39140d (.triStar 24 0 (.erase10 2 2 13 26 1 8 0x5d669140e3cd (.erase10 2 2 13 26 3 4 0x69858d (.triStar 26 0 (.erase10 2 2 14 22 1 6 0x59140f38d (.erase10 2 2 14 23 0 7 0x185d641138d (.erase10 2 2 14 23 1 4 0x68e5cd (.erase10 2 2 15 22 0 6 0x5d158f38d (.erase10 2 2 16 22 1 6 0x59140f38d (.erase10 2 2 17 22 1 4 0x59140d (.failExc10 3 0 7 0x1359138a202 (.failContra10 3 1 7 0x1548c34b244))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g2_ok :
    ∃ ts, checkModelList modelsShard3_c14_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 2 (.triStar 7 1 (.triStar 6 1 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 9 0x124d550b24f28d (.failContra10 2 1 6 0x5ce207183)))))))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 8 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 8 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g3_ok :
    ∃ ts, checkModelList modelsShard3_c14_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 4 2 (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 7 0x1251324f346 (.failContra10 2 1 6 0x5d638a203))))),
    (.triStar 3 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 4 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g4_ok :
    ∃ ts, checkModelList modelsShard3_c14_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251324f346 (.failContra10 2 1 6 0x58e207143)))),
    (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x55430b1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g5_ok :
    ∃ ts, checkModelList modelsShard3_c14_g5 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 7 1 (.failExc10 2 0 8 0x49550d24f2c6 (.failContra10 2 1 6 0x58e207143)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x55430b1c6)))),
    (.triStar 5 2 (.triStar 7 1 (.triStar 3 2 (.failExc10 2 0 7 0x1251324f346 (.failContra10 2 1 6 0x5d638a207))))),
    (.triStar 5 2 (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x51344e206 (.failContra10 2 1 7 0x185d534c283)))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g6_ok :
    ∃ ts, checkModelList modelsShard3_c14_g6 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55430b207))),
    (.triStar 2 2 (.triStar 8 2 (.triStar 3 0 (.triStar 5 0 (.triStar 4 0 (.triStar 7 2 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x489185103 (.erase10 2 2 13 23 0 8 0x6965d03d138d (.erase10 2 2 13 23 3 8 0x6985913ce5cd (.triStar 23 1 (.erase10 2 2 14 22 0 7 0x185d644f38d (.erase10 2 2 14 22 3 7 0x185d644f38d (.triStar 14 1 (.failExc10 3 0 5 0x164cd282 (.failContra10 3 1 6 0x5d438b184))))))))))))))))),
    (.triStar 5 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 6 0x55430b207))),
    (.triStar 8 2 (.triStar 6 1 (.triStar 8 1 (.failExc10 2 0 8 0x49350f24d287 (.failContra10 2 1 6 0x5d638b183)))))
  ], by decide +kernel⟩

private theorem certsShard3_c14_g7_ok :
    ∃ ts, checkModelList modelsShard3_c14_g7 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 6 0x55430b207))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c14` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c14_ok :
    ∃ ts, checkModelList modelsShard3_c14 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c14_g0_ok) certsShard3_c14_g1_ok) certsShard3_c14_g2_ok) certsShard3_c14_g3_ok) certsShard3_c14_g4_ok) certsShard3_c14_g5_ok) certsShard3_c14_g6_ok) certsShard3_c14_g7_ok

end ClassicalSchur.TriangleRamseyFour62
