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
# Mode-1 refutation certificates, shard 2, part 7 (chunks 14 to 18, 72 models, 794 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c14_g0_ok :
    ∃ ts, checkModelList modelsShard2_c14_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 2 (.triStar 5 0 (.triStar 7 0 (.triStar 2 1 (.triStar 6 1 (.triStar 4 0 (.triStar 6 0 (.triStar 3 1 (.triStar 7 1 (.triStar 2 0 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 24 3 8 0x65761140f38d (.erase10 2 2 13 25 1 8 0x40f39a5d960d (.erase10 2 2 13 26 3 6 0x6cd699617 (.erase10 2 2 13 27 0 7 0x1b5d13993cd (.erase10 2 2 14 23 3 7 0x1a6d13d738d (.erase10 2 2 14 26 1 5 0x1a61738d (.erase10 2 2 14 26 3 4 0x69738d (.triStar 14 0 (.erase10 2 2 15 23 1 5 0x183d738d (.erase10 2 2 15 24 0 5 0x185cf38d (.erase10 2 2 16 23 3 6 0x5d140f38d (.erase10 2 2 16 24 1 5 0x185d038d (.erase10 2 2 16 24 3 4 0x6103cd (.triStar 24 0 (.erase10 2 2 17 23 0 5 0x1845738d (.erase10 2 2 17 23 3 4 0x5d140f (.triStar 23 1 (.erase10 2 2 17 26 3 4 0x69140e (.triStar 17 0 (.failExc10 3 0 5 0x195cf342 (.erase10 3 2 8 22 3 6 0x496450308 (.erase10 3 2 12 18 3 5 0x1a312248 (.failExc10 4 0 6 0x61538b182 (.failContra10 4 1 5 0x1648c203))))))))))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 4 1 (.triStar 6 0 (.triStar 7 1 (.triStar 4 0 (.triStar 7 0 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 24 0 8 0x6995d03ce60d (.erase10 2 2 13 25 1 7 0x1765840f38d (.erase10 2 2 13 27 0 7 0x176d93913cd (.erase10 2 2 14 23 0 8 0x40f69961738d (.erase10 2 2 14 27 1 5 0x1745b38d (.erase10 2 2 14 27 3 6 0x5cf6d138d (.triStar 27 0 (.erase10 2 2 15 23 1 5 0x183d738d (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 7 0x1448b28e205)))))))))))))))))))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 6 0 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 23 0 8 0x69961044e357 (.erase10 2 2 13 25 1 7 0x1a61039944d (.erase10 2 2 13 25 3 7 0x1139a6195cd (.erase10 2 2 14 24 0 7 0x1961741138d (.erase10 2 2 14 25 1 5 0x1961738d (.erase10 2 2 15 23 0 6 0x6115cf38d (.erase10 2 2 16 23 1 6 0x5d140f38d (.erase10 2 2 17 23 1 4 0x5d140d (.failExc10 3 0 5 0x195d1382 (.failContra10 3 1 6 0x5123081c4)))))))))))))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c6 (.failContra10 2 2 9 0x1b65a610251304)))
  ], by decide +kernel⟩

private theorem certsShard2_c14_g1_ok :
    ∃ ts, checkModelList modelsShard2_c14_g1 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 5 2 (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 25 1 8 0x61a40e5cf64d (.erase10 2 2 15 23 1 8 0x41a60e6573cd (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 9 0x1461548a38b205)))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 0 (.triStar 5 0 (.triStar 4 1 (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 25 3 9 0x1a6195d13d038d (.erase10 2 2 13 26 3 8 0x3d95ce61068d (.triStar 13 1 (.erase10 2 2 15 23 0 8 0x65844d6d73ce (.erase10 2 2 16 23 1 8 0x6585d140f38d (.erase10 2 2 16 24 3 7 0x1961740f38d (.triStar 24 1 (.failExc10 3 1 7 0x184d2349207 (.failContra10 3 2 6 0x6da40f144))))))))))))))))))),
    (.triStar 2 2 (.triStar 6 1 (.failExc10 4 1 6 0x6d84091c5 (.failContra10 4 2 6 0x5d338d0c2)))),
    (.triStar 3 2 (.failExc10 2 0 6 0x5133cd1c6 (.failContra10 2 1 9 0x1761654a38b245)))
  ], by decide +kernel⟩

private theorem certsShard2_c14_g2_ok :
    ∃ ts, checkModelList modelsShard2_c14_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x12513211386 (.failContra10 2 1 6 0x5d63091c3))))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x5542ca1c6)))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4c9488143 (.failContra10 2 1 6 0x5542ca1c6)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 6 0x5542ca1c6))))
  ], by decide +kernel⟩

private theorem certsShard2_c14_g3_ok :
    ∃ ts, checkModelList modelsShard2_c14_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 7 1 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 2 9 0x1b69864d45038f))))))))),
    (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x5942ca1c6)))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251520f347 (.failContra10 2 1 6 0x5d62c9183)))),
    (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 6 0x5542ca1c6))))
  ], by decide +kernel⟩

private theorem certsShard2_c14_g4_ok :
    ∃ ts, checkModelList modelsShard2_c14_g4 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 7 1 (.triStar 5 0 (.triStar 7 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 23 1 6 0x6995d03cd (.erase10 2 2 13 24 0 8 0x5da6503ce60d (.erase10 2 2 13 24 3 9 0x1769961140f38d (.triStar 24 1 (.erase10 2 2 13 25 3 4 0x6585cd (.erase10 2 2 14 23 0 8 0x65761140f38d (.erase10 2 2 14 23 3 6 0x3ce6995cd (.triStar 14 1 (.erase10 2 2 14 25 3 5 0x173d938d (.triStar 25 0 (.erase10 2 2 15 24 3 6 0x61140f38d (.triStar 15 0 (.failExc10 3 0 5 0x1750d282 (.failContra10 3 1 6 0x61538b185)))))))))))))))))))))),
    (.triStar 5 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 6 0x5942ca1c6)))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251520f347 (.failContra10 2 1 6 0x5d638b185))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 6 0x4883cd287 (.failContra10 2 1 6 0x5d638b185))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c14` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c14_ok :
    ∃ ts, checkModelList modelsShard2_c14 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c14_g0_ok) certsShard2_c14_g1_ok) certsShard2_c14_g2_ok) certsShard2_c14_g3_ok) certsShard2_c14_g4_ok

private theorem certsShard2_c15_g0_ok :
    ∃ ts, checkModelList modelsShard2_c15_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 6 1 (.triStar 7 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 5 2 (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 23 1 6 0x6995d03cd (.erase10 2 2 13 24 1 8 0x69961140f38d (.erase10 2 2 13 24 3 9 0x1a5d961140f38d (.erase10 2 2 13 25 1 8 0x3903da5d960d (.erase10 2 2 13 26 3 6 0x3d85d068d (.erase10 2 2 13 27 0 6 0x41b5cf64d (.erase10 2 2 14 23 1 6 0x3db61738d (.erase10 2 2 14 23 3 8 0x69765140f38d (.erase10 2 2 14 26 1 5 0x1a61738d (.erase10 2 2 14 26 3 4 0x69738d (.triStar 14 0 (.erase10 2 2 15 23 1 5 0x183d738d (.erase10 2 2 15 24 0 5 0x185cf38d (.erase10 2 2 16 24 1 5 0x185d038d (.erase10 2 2 16 24 3 4 0x6103cd (.triStar 24 0 (.failExc10 3 0 7 0x145cf34a1c2 (.failContra10 3 2 5 0x1a4d0244))))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 6 0x5942ca1c6)))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x155133cd287 (.failContra10 2 1 6 0x5d638b185))))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 4 2 (.triStar 7 1 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 2 6 0x6da40f144 (.erase10 2 0 8 18 2 10 0x5924d55112ca20e (.erase10 2 0 8 19 1 8 0x49551138a213 (.erase10 2 0 8 19 3 9 0x125544cb44e288 (.triStar 19 2 (.triStar 8 2 (.erase10 2 0 8 20 3 4 0x513488 (.erase10 2 0 10 18 1 8 0x4944cb44e288 (.erase10 2 0 10 18 3 6 0x38a554488 (.triStar 18 2 (.erase10 2 0 14 18 3 4 0x48e288 (.failExc10 3 0 5 0x1448e207 (.failContra10 3 1 5 0x154d1282))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c15_g1_ok :
    ∃ ts, checkModelList modelsShard2_c15_g1 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 7 1 (.triStar 4 0 (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 1 6 0x59530b1c5 (.failContra10 2 2 9 0x1a5d961140f34e)))))))),
    (.triStar 3 0 (.triStar 6 2 (.triStar 7 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 1 6 0x59530b1c5 (.erase10 2 2 13 23 0 9 0x1865a5cf45034e (.erase10 2 2 13 24 0 10 0x6d961a3d140e357 (.erase10 2 2 13 25 1 8 0x6995cf45038d (.erase10 2 2 13 25 3 7 0x1139a619357 (.erase10 2 2 13 27 1 7 0x1139b6195cd (.erase10 2 2 13 27 3 4 0x6d95cd (.erase10 2 2 14 24 0 7 0x1865b41138d (.erase10 2 2 14 25 1 5 0x1961738d (.erase10 2 2 15 23 0 6 0x6115cf38d (.erase10 2 2 16 23 1 6 0x5d140f38d (.erase10 2 2 17 23 1 4 0x5d140d (.failExc10 3 0 5 0x195d1382 (.failContra10 3 1 6 0x5523081c4)))))))))))))))))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd1c5 (.failContra10 2 1 6 0x5952ca183))),
    (.triStar 6 2 (.triStar 6 1 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 1 6 0x59530b1c5 (.erase10 2 2 13 24 0 10 0x65a61b5d140f34e (.failExc10 5 0 6 0x69540c183 (.failContra10 5 1 7 0x1461324d282))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c15_g2_ok :
    ∃ ts, checkModelList modelsShard2_c15_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 0 (.failExc10 4 0 9 0x1269951120f306 (.failContra10 4 1 7 0x1b55840b247)))),
    (.triStar 5 0 (.failExc10 2 0 9 0x125544c844e2c5 (.failContra10 2 1 6 0x5d63091c3))),
    (.triStar 2 2 (.triStar 6 1 (.triStar 6 2 (.triStar 4 0 (.triStar 3 0 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 1 6 0x59530b1c5 (.erase10 2 2 13 25 3 8 0x6996113ce40d (.erase10 2 2 13 26 3 8 0x6176913d038d (.triStar 13 1 (.erase10 2 2 13 27 1 8 0x40e6576d835a (.erase10 2 2 14 26 1 5 0x1b40e35a (.erase10 2 2 14 27 0 8 0x6586d744f34e (.erase10 2 2 15 23 0 8 0x61b5da40f38d (.erase10 2 2 15 25 0 6 0x69934e5cf (.erase10 2 2 16 23 1 8 0x6585d140f38d (.erase10 2 2 16 24 3 7 0x1961740f38d (.triStar 24 1 (.failExc10 4 0 6 0x69640b182 (.failContra10 4 1 9 0x126d54c83cc285))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 6 1 (.triStar 3 1 (.triStar 4 2 (.triStar 7 0 (.triStar 4 1 (.triStar 2 1 (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x59538b184 (.erase10 2 2 9 24 0 9 0x196d761140c289 (.erase10 2 2 9 25 1 6 0x4195cc609 (.erase10 2 2 9 25 3 7 0x1b65840c289 (.erase10 2 2 9 27 3 4 0x6d95c9 (.erase10 2 2 10 23 1 6 0x61730a649 (.erase10 2 2 10 23 3 6 0x29061b5c9 (.triStar 10 0 (.triStar 23 0 (.erase10 2 2 10 27 3 5 0x1741b289 (.erase10 2 2 12 27 1 5 0x1741b30a (.erase10 2 2 17 23 3 6 0x5d140c289 (.erase10 2 2 17 27 0 5 0x1b5d130a (.erase10 2 2 17 27 3 4 0x6d130a (.triStar 27 1 (.failExc10 3 0 6 0x55644e2c5 (.failContra10 3 1 5 0x185cc242)))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c15_g3_ok :
    ∃ ts, checkModelList modelsShard2_c15_g3 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x12513211385 (.failContra10 2 1 6 0x5d63091c3))))),
    (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 9 0x125154d120e2c5 (.failContra10 2 1 7 0x195d634a247)))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 0 (.triStar 4 0 (.triStar 6 1 (.triStar 5 0 (.triStar 3 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 24 1 7 0x1961140f38d (.erase10 2 2 13 24 3 8 0x5d961140f38d (.erase10 2 2 13 25 3 9 0x176d865044f38d (.erase10 2 2 13 26 1 8 0x6976cf44e60d (.erase10 2 2 13 26 3 8 0x6976cf44e60d (.erase10 2 2 14 23 1 4 0x68e5cd (.erase10 2 2 14 23 3 7 0x1a65740f38d (.erase10 2 2 15 23 3 7 0x185d140f38d (.erase10 2 2 15 24 0 5 0x185cf38d (.erase10 2 2 15 24 3 4 0x6173cd (.triStar 24 1 (.failExc10 3 0 5 0x153cd5c2 (.failContra10 3 1 6 0x6133891c4))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c15` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c15_ok :
    ∃ ts, checkModelList modelsShard2_c15 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c15_g0_ok) certsShard2_c15_g1_ok) certsShard2_c15_g2_ok) certsShard2_c15_g3_ok

private theorem certsShard2_c16_g0_ok :
    ∃ ts, checkModelList modelsShard2_c16_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 24 1 8 0x6995d13ce60d (.erase10 2 2 13 24 3 9 0x1a5d961140f38d (.erase10 2 2 13 25 3 8 0x3903da5d960d (.triStar 25 1 (.erase10 2 2 13 26 1 8 0x5da6513903cd (.erase10 2 2 13 26 3 8 0x6da5cf44e60d (.erase10 2 2 14 23 1 4 0x68e5cd (.erase10 2 2 14 23 3 6 0x5da3d038d (.erase10 2 2 15 23 3 7 0x185d140f38d (.erase10 2 2 15 24 0 5 0x185cf38d (.erase10 2 2 15 24 3 4 0x6173cd (.triStar 24 1 (.failExc10 3 0 5 0x153cd5c2 (.failContra10 3 1 6 0x6123881c6))))))))))))))))))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 6 1 (.triStar 3 0 (.triStar 6 2 (.triStar 7 1 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 23 1 8 0x6d95d038f351 (.erase10 2 2 13 24 0 8 0x3ce69760d459 (.erase10 2 2 13 26 3 9 0x1761968f39140d (.erase10 2 2 13 27 3 7 0x1045a65b60d (.erase10 2 2 14 23 1 8 0x6da5d134f390 (.erase10 2 2 15 23 0 8 0x6983513d95ce (.erase10 2 2 15 26 3 7 0x1a64d4503ce (.erase10 2 2 17 23 1 6 0x5da35140f (.failExc10 3 0 7 0x145d138a1c2 (.failContra10 3 1 7 0x166152cd304))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 1 (.triStar 4 2 (.triStar 6 1 (.triStar 5 2 (.triStar 7 1 (.triStar 6 0 (.triStar 4 1 (.failExc10 2 1 6 0x6173891c3 (.erase10 2 0 8 18 2 6 0x55448f348 (.erase10 2 0 8 19 2 8 0x5544cb3cd288 (.erase10 2 0 8 19 3 9 0x154944cb3cd288 (.erase10 2 0 8 20 2 8 0x28f3554944c8 (.erase10 2 0 8 21 3 6 0x35348f548 (.erase10 2 0 8 22 1 6 0x3d648d508 (.erase10 2 0 8 22 3 7 0x1650f2d3288 (.triStar 8 2 (.erase10 2 0 10 18 2 6 0x3564d2288 (.erase10 2 0 10 18 3 8 0x55250b3cd288 (.triStar 18 1 (.erase10 2 0 10 22 3 5 0x13356288 (.triStar 10 2 (.erase10 2 0 11 18 1 5 0x132d2288 (.erase10 2 0 11 18 3 7 0x1348f34b288 (.triStar 18 2 (.failExc10 3 0 5 0x1348a207 (.failContra10 3 1 5 0x1650d2c2))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 24 0 9 0x1b65761044f38d (.erase10 2 2 13 24 3 8 0x65761140f38d (.triStar 24 1 (.erase10 2 2 13 25 3 7 0x1961140f38d (.failExc10 3 0 5 0x143cd642 (.failContra10 3 1 6 0x60e1c6144))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c16_g1_ok :
    ∃ ts, checkModelList modelsShard2_c16_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 1 (.triStar 4 0 (.triStar 5 1 (.triStar 5 2 (.triStar 7 1 (.triStar 3 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 24 0 8 0x65768f40e60d (.erase10 2 2 13 24 3 9 0x1969761140f38d (.triStar 24 1 (.erase10 2 2 13 25 3 4 0x6585cd (.failExc10 3 0 5 0x143cd642 (.failContra10 3 1 6 0x6123881c6))))))))))))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 7 1 (.triStar 3 0 (.triStar 5 2 (.triStar 6 1 (.triStar 7 0 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 23 0 9 0xe3d03596d85da (.erase10 2 2 13 25 3 8 0x61a64f39140d (.triStar 25 0 (.erase10 2 2 14 24 0 7 0x1765841138d (.erase10 2 2 15 24 3 6 0x5d844f38d (.erase10 2 2 17 24 3 6 0x6103ce44d (.triStar 17 0 (.failExc10 3 0 6 0x65444a1c2 (.failContra10 3 1 7 0x1649834b204))))))))))))))))))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 3 1 (.triStar 6 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 9 0x124d550b20d28f (.failContra10 2 1 6 0x5ce1c6143)))))))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 0 9 0x1551348a20b3cd (.failContra10 2 1 6 0x5ce1c6143)))))
  ], by decide +kernel⟩

private theorem certsShard2_c16_g2_ok :
    ∃ ts, checkModelList modelsShard2_c16_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 1 (.triStar 3 1 (.triStar 6 1 (.triStar 4 1 (.failExc10 2 0 7 0x1349634a20f (.failContra10 2 1 6 0x5ce1c6143))))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 6 1 (.triStar 4 0 (.triStar 7 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 2 9 0x1b6995ce4503cd)))))))),
    (.triStar 2 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 0 (.triStar 6 1 (.triStar 7 0 (.triStar 6 2 (.triStar 7 1 (.triStar 2 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 23 0 9 0x103d16da6585cd (.erase10 2 2 13 23 1 9 0x1b69764e4503cd (.erase10 2 2 13 25 3 9 0x1a61764f39140d (.triStar 25 0 (.erase10 2 2 13 27 1 8 0x6176d140e3cd (.erase10 2 2 13 27 3 4 0x6d95cd (.triStar 27 0 (.erase10 2 2 14 23 1 4 0x64e5cd (.erase10 2 2 14 24 0 7 0x195d841138d (.erase10 2 2 14 24 1 4 0x6ce60d (.erase10 2 2 14 25 1 5 0x1961738d (.erase10 2 2 15 23 0 6 0x6115cf38d (.erase10 2 2 16 23 0 4 0x5d038d (.erase10 2 2 16 23 1 6 0x5d140f38d (.erase10 2 2 17 23 1 4 0x5d140d (.failExc10 3 0 5 0x195d1382 (.failContra10 3 1 9 0x154d648d30b209))))))))))))))))))))))))))))),
    (.failExc10 2 1 6 0x5ce1c6143 (.failContra10 2 2 9 0x186da649450304))
  ], by decide +kernel⟩

private theorem certsShard2_c16_g3_ok :
    ∃ ts, checkModelList modelsShard2_c16_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 5 1 (.triStar 7 1 (.triStar 4 0 (.triStar 6 0 (.triStar 5 0 (.failExc10 2 0 6 0x4c9488143 (.failContra10 2 2 9 0x185d968e35140f)))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c16` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c16_ok :
    ∃ ts, checkModelList modelsShard2_c16 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c16_g0_ok) certsShard2_c16_g1_ok) certsShard2_c16_g2_ok) certsShard2_c16_g3_ok

private theorem certsShard2_c17_g0_ok :
    ∃ ts, checkModelList modelsShard2_c17_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.triStar 7 1 (.triStar 4 0 (.triStar 6 1 (.triStar 2 0 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 24 0 9 0xe44f65a6d85cd (.erase10 2 2 13 24 1 9 0x1b6585d03913cd (.erase10 2 2 13 25 1 8 0x61765140e3cd (.erase10 2 2 13 25 3 8 0x6da5d140f64d (.triStar 25 0 (.erase10 2 2 14 23 0 7 0x1769940f38d (.erase10 2 2 14 23 1 4 0x64e5cd (.erase10 2 2 14 24 1 5 0x1864f38d (.erase10 2 2 15 23 1 5 0x183d738d (.erase10 2 2 15 23 3 6 0x4195cf38d (.triStar 23 0 (.erase10 2 2 15 24 1 5 0x185cf38d (.erase10 2 2 16 24 1 6 0x61140f38d (.failExc10 3 0 7 0x1560c40e2c2 (.failContra10 3 2 6 0x48f3481c5)))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 6 1 (.triStar 5 1 (.triStar 7 1 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 1 6 0x6173891c6 (.erase10 2 0 8 18 2 6 0x55448f348 (.erase10 2 0 8 19 1 8 0x49550f34a4c8 (.erase10 2 0 8 19 3 9 0x125544cb3cd288 (.triStar 19 2 (.erase10 2 0 8 20 3 4 0x513488 (.erase10 2 0 8 22 3 6 0x2ca5164c8 (.erase10 2 0 10 18 1 8 0x5124cb3cd288 (.erase10 2 0 10 18 3 6 0x34a554488 (.triStar 10 2 (.erase10 2 0 10 20 3 5 0x12354288 (.erase10 2 0 11 18 3 6 0x48d3cb288 (.triStar 18 1 (.erase10 2 0 11 19 3 4 0x4cb288 (.triStar 19 2 (.erase10 2 0 11 20 2 5 0x123542ca (.erase10 2 0 11 20 3 4 0x5122c8 (.triStar 11 1 (.triStar 20 1 (.erase10 2 0 13 21 1 4 0x54d2c8 (.failExc10 3 0 5 0x105922c8 (.failContra10 3 2 5 0x1550f342))))))))))))))))))))))))))))),
    (.triStar 5 2 (.triStar 6 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 8 0x49454e288447 (.failContra10 2 1 7 0x195d834c2c3)))))),
    (.triStar 5 1 (.triStar 7 0 (.failExc10 2 0 6 0x512288103 (.failContra10 2 1 6 0x59530b185))))
  ], by decide +kernel⟩

private theorem certsShard2_c17_g1_ok :
    ∃ ts, checkModelList modelsShard2_c17_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 0 (.triStar 7 1 (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 24 3 9 0x1a65761140f38d (.erase10 2 2 13 25 3 8 0x40f39a5d960d (.triStar 25 1 (.erase10 2 2 13 26 1 7 0x1961a40f38d (.erase10 2 2 13 26 3 6 0x3da5ce60d (.triStar 13 0 (.erase10 2 2 14 23 3 6 0x5da3d038d (.erase10 2 2 15 23 3 7 0x185d140f38d (.triStar 15 1 (.erase10 2 2 15 26 3 4 0x6903cd (.triStar 15 0 (.erase10 2 2 16 23 3 5 0x1841738d (.erase10 2 2 16 25 3 5 0x195d03cd (.triStar 25 0 (.failExc10 3 0 6 0x5d534b142 (.failContra10 3 2 6 0x4da450244))))))))))))))))))))))),
    (.triStar 4 0 (.triStar 7 1 (.failExc10 2 0 6 0x512248103 (.failContra10 2 1 6 0x59530b185)))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251320f345 (.failContra10 2 1 6 0x5d638a1c3))))),
    (.triStar 2 2 (.triStar 7 0 (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 24 3 9 0x1a65761140f38d (.erase10 2 2 13 25 3 8 0x6d76503913cd (.triStar 25 1 (.erase10 2 2 13 26 1 9 0x1769865140f38d (.erase10 2 2 13 26 3 6 0x3da5ce60d (.erase10 2 2 14 23 3 6 0x5da3d038d (.erase10 2 2 15 23 3 7 0x185d140f38d (.triStar 15 1 (.failExc10 3 0 6 0x5d534b142 (.failContra10 3 1 6 0x6123881c6)))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c17_g2_ok :
    ∃ ts, checkModelList modelsShard2_c17_g2 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 5 1 (.triStar 6 1 (.triStar 5 0 (.triStar 4 0 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 24 0 6 0x6585d138d (.erase10 2 2 13 26 3 8 0x6176913d038d (.erase10 2 2 14 25 1 8 0x6985d035164e (.erase10 2 2 14 26 0 7 0x1a6193d134e (.erase10 2 2 15 23 0 8 0x6983513d95ce (.erase10 2 2 15 26 3 7 0x1a64d4503ce (.erase10 2 2 16 23 0 8 0x6195cf45034e (.erase10 2 2 17 23 1 6 0x5da35140f (.failExc10 3 0 5 0x195d1382 (.failContra10 3 2 6 0x6d33ca184)))))))))))))))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 6 0 (.failExc10 2 0 8 0x49550d20f2c5 (.failContra10 2 1 6 0x5d638a1c3))))),
    (.triStar 6 2 (.triStar 4 1 (.triStar 5 2 (.failExc10 3 0 7 0x1855a40e2c2 (.failContra10 3 1 6 0x6d3449144))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 7 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 6 0x59530b185 (.failContra10 2 2 6 0x61b34f390)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c17_g3_ok :
    ∃ ts, checkModelList modelsShard2_c17_g3 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251320f345 (.failContra10 2 1 6 0x6163891c6))))),
    (.triStar 7 0 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 1 7 0x185d534c243 (.failContra10 2 2 6 0x6993ca184))))),
    (.triStar 2 2 (.triStar 4 2 (.triStar 2 0 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 5 0 (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 23 0 8 0x69961044e5cd (.erase10 2 2 13 25 3 8 0x69864f39140d (.triStar 25 0 (.erase10 2 2 13 27 1 7 0x185db40f38d (.erase10 2 2 13 27 3 4 0x6d95cd (.triStar 27 0 (.erase10 2 2 14 24 0 7 0x195d841138d (.erase10 2 2 14 25 1 5 0x1961738d (.erase10 2 2 15 23 0 6 0x6115cf38d (.erase10 2 2 16 23 0 4 0x5d038d (.erase10 2 2 16 23 1 6 0x5d140f38d (.erase10 2 2 17 23 1 4 0x5d140d (.failExc10 3 0 5 0x195d1382 (.failContra10 3 1 9 0x1251654d20c2c9))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 6 1 (.failExc10 2 0 8 0x49550d20f2c5 (.failContra10 2 1 6 0x58e1c6103))))
  ], by decide +kernel⟩

private theorem certsShard2_c17_g4_ok :
    ∃ ts, checkModelList modelsShard2_c17_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 3 0 7 0x1859538c2c2 (.failContra10 3 1 6 0x513289185)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c17` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c17_ok :
    ∃ ts, checkModelList modelsShard2_c17 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c17_g0_ok) certsShard2_c17_g1_ok) certsShard2_c17_g2_ok) certsShard2_c17_g3_ok) certsShard2_c17_g4_ok

private theorem certsShard2_c18_g0_ok :
    ∃ ts, checkModelList modelsShard2_c18_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.triStar 7 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 6 0x54c58b185 (.failContra10 2 2 9 0x186d95d13d038d))))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 7 0x1251320f345 (.failContra10 2 1 6 0x5d63891c6))))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x51344e1c5 (.failContra10 2 1 7 0x185d534c243))))),
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x513288103 (.failContra10 2 1 6 0x59530b185))))
  ], by decide +kernel⟩

private theorem certsShard2_c18_g1_ok :
    ∃ ts, checkModelList modelsShard2_c18_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 6 0x513288103 (.failContra10 2 1 6 0x59530b185)))),
    (.triStar 4 2 (.failExc10 2 0 9 0x125535083cd2c5 (.failContra10 2 1 6 0x5d63891c6))),
    (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x51344e1c5 (.failContra10 2 2 6 0x6da40f103))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c18` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c18_ok :
    ∃ ts, checkModelList modelsShard2_c18 ts = true :=
  checkModelList_exists_append (certsShard2_c18_g0_ok) certsShard2_c18_g1_ok

end ClassicalSchur.TriangleRamseyFour62
