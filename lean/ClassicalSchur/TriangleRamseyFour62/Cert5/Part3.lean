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
# Mode-1 refutation certificates, shard 5, part 3 (chunks 3 to 5, 73 models, 584 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c3_g0_ok :
    ∃ ts, checkModelList modelsShard5_c3_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 9 0x1b61651138c283 (.failContra10 2 1 6 0x6573cd144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1b61651138c283 (.failContra10 2 1 6 0x6573cd144))),
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 9 0x1b61651138c283 (.failContra10 2 1 7 0x195d23cd204)))),
    (.triStar 7 0 (.triStar 3 1 (.triStar 5 2 (.triStar 4 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 10 0x6166d448e311288 (.failContra10 2 2 6 0x69540b185))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c3_g1_ok :
    ∃ ts, checkModelList modelsShard5_c3_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 3 1 (.triStar 5 2 (.triStar 4 1 (.triStar 6 2 (.triStar 7 1 (.failExc10 2 0 10 0x6d46164902cf348 (.failContra10 2 1 6 0x65738c103)))))))),
    (.triStar 3 0 (.triStar 4 1 (.failExc10 2 1 6 0x6573cd144 (.failContra10 2 2 7 0x1a55240b206)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x6573cd144 (.failContra10 2 2 7 0x1a55240b206)))),
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x195d23cd204 (.failContra10 2 2 6 0x69540b185))))
  ], by decide +kernel⟩

private theorem certsShard5_c3_g2_ok :
    ∃ ts, checkModelList modelsShard5_c3_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 1 7 0x185123ca204 (.failContra10 2 2 6 0x6d640b185))))),
    (.triStar 7 2 (.failExc10 4 0 9 0x186d55d138d2c3 (.failContra10 4 1 6 0x692408142))),
    (.triStar 2 0 (.triStar 5 1 (.triStar 7 2 (.triStar 7 1 (.triStar 3 1 (.triStar 5 2 (.triStar 6 2 (.triStar 4 1 (.failExc10 2 2 6 0x59344a1c6 (.erase10 2 0 8 21 2 8 0x5d934f490548 (.erase10 2 0 8 23 1 9 0x195d254f2d0348 (.erase10 2 0 8 27 2 9 0x1b5d234b3d5408 (.erase10 2 0 11 18 2 8 0x65548f40d2c8 (.erase10 2 0 11 21 3 5 0xf5522c8 (.erase10 2 0 11 23 1 5 0x174152c8 (.erase10 2 0 11 23 3 8 0x5d234f5502c8 (.triStar 23 2 (.erase10 2 0 13 18 1 6 0x5d240f34b (.erase10 2 0 13 23 2 4 0x5d234b (.erase10 2 0 13 23 3 5 0x1740d2c8 (.erase10 2 0 15 21 3 6 0x5503cd2c8 (.triStar 21 1 (.erase10 2 0 16 23 3 4 0x5d03cd (.failExc10 3 0 5 0x175503c4 (.failContra10 3 1 5 0x1b48b202))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 7 0 (.failExc10 2 1 6 0x6573cd144 (.failContra10 2 2 7 0x1355224b206)))))
  ], by decide +kernel⟩

private theorem certsShard5_c3_g3_ok :
    ∃ ts, checkModelList modelsShard5_c3_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 2 (.triStar 4 1 (.failExc10 2 1 7 0x195173cd284 (.failContra10 2 2 6 0x5532c9185))))),
    (.triStar 7 2 (.triStar 5 2 (.triStar 4 1 (.failExc10 3 0 7 0x1a5983503c2 (.failContra10 3 1 6 0x652308184))))),
    (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x1b59244c207 (.failContra10 2 2 6 0x5532c9185)))),
    (.triStar 2 0 (.triStar 6 0 (.triStar 3 1 (.triStar 3 2 (.triStar 7 2 (.triStar 5 2 (.triStar 6 1 (.triStar 4 1 (.failExc10 2 1 6 0x69838c103 (.erase10 2 0 8 21 2 8 0x6525cd3d0548 (.erase10 2 0 8 23 3 8 0x4955cd2d03c8 (.erase10 2 0 8 25 1 7 0x126552d0348 (.erase10 2 0 8 25 3 8 0x4995d02cf348 (.erase10 2 0 8 27 3 4 0x6d9488 (.erase10 2 0 11 18 3 6 0x4993cd2c8 (.erase10 2 0 11 23 2 6 0x6573cd2c8 (.erase10 2 0 11 23 3 4 0x5d22c8 (.triStar 11 1 (.failExc10 3 0 6 0x5d03cc1c4 (.failContra10 3 1 5 0x1b48b202))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c3_g4_ok :
    ∃ ts, checkModelList modelsShard5_c3_g4 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 6 2 (.triStar 4 1 (.failExc10 2 1 7 0x184943ca204 (.failContra10 2 2 6 0x593409185))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x186d2391207 (.failContra10 2 2 6 0x693409185))))),
    (.triStar 2 0 (.triStar 6 0 (.triStar 6 1 (.triStar 4 1 (.triStar 7 2 (.triStar 5 2 (.triStar 6 2 (.failExc10 2 1 6 0x69838c103 (.erase10 2 0 8 21 3 9 0x195d254b40f348 (.triStar 8 2 (.erase10 2 0 8 23 1 7 0x1955740f348 (.erase10 2 0 8 23 3 6 0x357490548 (.erase10 2 0 11 18 2 8 0x5525cd40f2c8 (.erase10 2 0 11 21 1 7 0x1754d40f2c8 (.erase10 2 0 11 23 1 5 0x123d72c8 (.erase10 2 0 13 18 3 5 0x173522c8 (.erase10 2 0 13 21 2 5 0x1241534b (.erase10 2 0 13 21 3 5 0x153cd2c8 (.erase10 2 0 15 21 3 4 0x5503cd (.erase10 2 0 16 23 3 6 0x5d03cd2c8 (.failExc10 3 0 5 0x175503c4 (.failContra10 3 1 6 0x592448142)))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.triStar 7 0 (.triStar 3 2 (.failExc10 2 2 6 0x69540b144 (.erase10 2 1 8 19 0 8 0x6544d224f288 (.erase10 2 1 8 23 2 9 0x144d25cf24d288 (.erase10 2 1 9 18 0 8 0x6544cf289488 (.erase10 2 1 9 19 0 9 0x195d348a3cd248 (.erase10 2 1 9 25 2 5 0x19213489 (.erase10 2 1 10 23 3 8 0x4d25cf34a248 (.erase10 2 1 10 25 3 8 0x4d264d3ca248 (.erase10 2 1 13 25 3 6 0x64a2483cd (.erase10 2 1 15 23 3 6 0x5ca2483cd (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 5 0x13489206))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c3_g5_ok :
    ∃ ts, checkModelList modelsShard5_c3_g5 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 1 (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 7 0x1b59244c207 (.failContra10 2 1 7 0x195d33cd243)))))),
    (.triStar 4 2 (.triStar 6 1 (.triStar 7 0 (.failExc10 2 0 7 0x1549944c207 (.failContra10 2 1 7 0x185133ca243))))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 6 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 7 0 (.failExc10 2 1 6 0x6573cd144 (.erase10 2 2 8 19 0 9 0x1a4d548a2502c8 (.erase10 2 2 8 20 1 9 0x1355251024b288 (.erase10 2 2 8 21 1 7 0x134902552c8 (.erase10 2 2 8 26 0 7 0x1351a2d0288 (.erase10 2 2 9 18 0 9 0x135154902ca248 (.erase10 2 2 9 19 0 6 0x2d54d2248 (.erase10 2 2 9 21 3 5 0x154d2248 (.erase10 2 2 9 26 3 5 0xb692248 (.erase10 2 2 10 18 0 4 0x48a248 (.erase10 2 2 10 18 1 7 0x134902ca248 (.erase10 2 2 10 21 0 4 0x552289 (.erase10 2 2 10 21 3 5 0x1540a248 (.erase10 2 2 11 26 3 6 0x6902ca248 (.erase10 2 2 16 21 3 4 0x5502ca (.failExc10 3 0 5 0x1a5502c2 (.failContra10 3 1 6 0x61638c144))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 5 2 (.failExc10 3 0 9 0x1a5d56503cd2c2 (.failContra10 3 1 7 0x1651838c284))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c3` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c3_ok :
    ∃ ts, checkModelList modelsShard5_c3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c3_g0_ok) certsShard5_c3_g1_ok) certsShard5_c3_g2_ok) certsShard5_c3_g3_ok) certsShard5_c3_g4_ok) certsShard5_c3_g5_ok

private theorem certsShard5_c4_g0_ok :
    ∃ ts, checkModelList modelsShard5_c4_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.failExc10 2 1 6 0x6123c8184 (.failContra10 2 2 7 0x1651b40b285))))),
    (.triStar 6 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 7 0x1859238c207 (.failContra10 2 1 6 0x6573cd103))))),
    (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.failExc10 2 1 6 0x5d2348184 (.failContra10 2 2 7 0x1551a40b285))))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 7 0x1649838c207 (.failContra10 2 1 6 0x6573cd103)))))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g1_ok :
    ∃ ts, checkModelList modelsShard5_c4_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 7 0 (.failExc10 2 1 7 0x174993cd206 (.failContra10 2 2 6 0x69540b144))))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 5 0 9 0x1669561030e2c6 (.failContra10 5 1 7 0x194d73cd243)))),
    (.triStar 2 2 (.triStar 7 1 (.triStar 4 2 (.triStar 7 2 (.triStar 2 1 (.triStar 7 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 2 8 0x4db5102ca245 (.erase10 2 0 14 21 1 7 0x1955138c1c3 (.failExc10 4 0 7 0x17552351388 (.failContra10 4 1 6 0x5944091c3))))))))))))),
    (.triStar 3 0 (.triStar 7 2 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 1 6 0x6573cd144))))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g2_ok :
    ∃ ts, checkModelList modelsShard5_c4_g2 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 1 7 0x1255920f2c4)))),
    (.triStar 7 2 (.triStar 5 2 (.triStar 6 0 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 1 7 0x195523cb204))))),
    (.triStar 2 1 (.triStar 7 1 (.triStar 6 0 (.failExc10 3 0 6 0x69640c184 (.failContra10 3 2 7 0x1855738d2c5))))),
    (.triStar 2 1 (.triStar 7 1 (.triStar 7 0 (.failExc10 3 0 6 0x6d640c184 (.failContra10 3 2 7 0x1a55938d285)))))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g3_ok :
    ∃ ts, checkModelList modelsShard5_c4_g3 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 2 6 0x69440a1c4)))),
    (.triStar 7 2 (.triStar 4 2 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 0 7 0x1b59244c206 (.failContra10 2 1 7 0x154d93cb243)))))),
    (.triStar 5 2 (.triStar 3 1 (.triStar 7 0 (.failExc10 2 0 7 0x1649a40d207 (.failContra10 2 1 7 0x1955338a243))))),
    (.triStar 7 1 (.failExc10 2 0 6 0x61640c183 (.failContra10 2 2 9 0x1a5d550e34b284)))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g4_ok :
    ∃ ts, checkModelList modelsShard5_c4_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 1 7 0x154993cb204)))),
    (.triStar 7 1 (.triStar 2 1 (.triStar 6 0 (.failExc10 3 0 6 0x69640c184 (.failContra10 3 2 7 0x1755334b245))))),
    (.triStar 4 0 (.triStar 7 2 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 2 6 0x69440a1c5)))),
    (.triStar 6 1 (.triStar 7 2 (.triStar 3 0 (.triStar 4 0 (.triStar 2 2 (.triStar 3 2 (.triStar 5 2 (.triStar 6 2 (.triStar 7 0 (.failExc10 6 0 6 0x5522c8103 (.erase10 6 1 9 20 2 8 0x5da4d134a254 (.erase10 6 1 10 19 2 8 0x44d5da513289 (.erase10 6 1 12 26 2 5 0x1368d30a (.erase10 6 1 12 26 3 7 0x1369434c289 (.failExc10 7 0 5 0x144ca242 (.failContra10 7 1 7 0x1669034c103))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g5_ok :
    ∃ ts, checkModelList modelsShard5_c4_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 7 0x1649a44c206 (.failContra10 2 1 7 0x195533cb243))))),
    (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 2 6 0x5d440a144)))),
    (.triStar 5 0 (.triStar 7 2 (.triStar 3 1 (.failExc10 2 0 7 0x186d2391206 (.failContra10 2 1 7 0x154d93cb243))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 2 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 7 0x185923cd207 (.erase10 2 1 12 19 0 7 0x194ce309143 (.erase10 2 2 17 21 0 7 0x145512ca184 (.failExc10 3 0 7 0x1959338d247 (.erase10 3 1 16 20 0 7 0x12510288182 (.erase10 3 2 15 21 0 7 0x1754f30b144 (.failExc10 4 0 7 0x185d43cc287 (.erase10 4 1 16 19 0 7 0x154d02c9185 (.erase10 4 2 14 18 0 7 0x1648e3480c2 (.failExc10 5 0 7 0x195d538c2c7 (.erase10 5 1 13 20 0 7 0x1850f34a102 (.erase10 5 2 17 18 0 7 0x13491248183 (.failExc10 7 1 7 0x144d034c289 (.failContra10 7 2 7 0x154913ce2c8)))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g6_ok :
    ∃ ts, checkModelList modelsShard5_c4_g6 ts = true :=
  ⟨[
    (.triStar 7 2 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 1 9 0x1765348d3c9205))),
    (.triStar 3 0 (.triStar 7 2 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 1 6 0x6573cd144)))),
    (.triStar 3 0 (.triStar 7 2 (.failExc10 2 0 6 0x6d844e183 (.failContra10 2 2 6 0x69640c144)))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 6 0x6d24481c6 (.failContra10 2 1 7 0x195d33cd243)))))
  ], by decide +kernel⟩

private theorem certsShard5_c4_g7_ok :
    ∃ ts, checkModelList modelsShard5_c4_g7 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 2 (.triStar 7 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 1 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 2 2 (.triStar 4 2 (.failExc10 2 2 6 0x5d444b185 (.erase10 2 0 8 22 2 8 0x69848d3d0588 (.erase10 2 0 12 22 3 8 0x69258f40d308 (.erase10 2 0 13 22 1 7 0x1258f310348 (.erase10 2 0 13 22 3 6 0x58f30840d (.erase10 2 1 9 21 2 7 0x1954e2891c3 (.erase10 2 1 10 19 2 7 0x194ce2891c3 (.failExc10 4 0 7 0x1959038d185 (.failContra10 4 1 7 0x1551344b24a))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c4` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c4_ok :
    ∃ ts, checkModelList modelsShard5_c4 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c4_g0_ok) certsShard5_c4_g1_ok) certsShard5_c4_g2_ok) certsShard5_c4_g3_ok) certsShard5_c4_g4_ok) certsShard5_c4_g5_ok) certsShard5_c4_g6_ok) certsShard5_c4_g7_ok

private theorem certsShard5_c5_g0_ok :
    ∃ ts, checkModelList modelsShard5_c5_g0 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 2 1 (.triStar 4 1 (.triStar 3 2 (.triStar 5 2 (.triStar 7 2 (.triStar 6 1 (.failExc10 3 1 6 0x5d2408102 (.erase10 3 0 9 22 1 8 0x61368e351256 (.erase10 3 0 9 24 3 8 0x69858e311349 (.erase10 3 0 12 19 2 5 0x16353309 (.erase10 3 0 12 19 3 5 0x16353309 (.erase10 3 0 12 26 1 8 0x61369138d24c (.erase10 3 0 13 22 2 8 0x61a4cc25158d (.erase10 3 0 17 26 2 6 0x693391309 (.failExc10 6 0 7 0x154cc2c9102 (.failContra10 6 1 5 0x1a591343))))))))))))))))),
    (.triStar 6 2 (.failExc10 2 0 6 0x6d840f1c3 (.failContra10 2 1 9 0x135d948c251205))),
    (.triStar 3 1 (.failExc10 2 0 6 0x6d24481c6 (.failContra10 2 1 9 0x195d54cf34b243))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 4 0 (.triStar 3 2 (.triStar 6 0 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 2 6 0x69640c103 (.erase10 2 1 9 20 0 9 0x195d44cb28f349 (.erase10 2 1 9 21 2 9 0x155d44cf2ca349 (.erase10 2 1 9 25 0 9 0xd2ca5544d93c9 (.erase10 2 1 10 19 0 9 0x155174cf2cd289 (.erase10 2 1 10 20 0 6 0x357513289 (.erase10 2 1 10 21 0 4 0x5544ca (.erase10 2 1 10 21 3 5 0x15513289 (.erase10 2 1 11 19 2 7 0x144cf34b289 (.erase10 2 1 11 20 0 4 0x50b289 (.erase10 2 1 11 20 3 5 0x144cb289 (.erase10 2 1 13 19 2 4 0x4cd2ca (.erase10 2 1 15 19 0 4 0x4cf34a (.failExc10 3 1 5 0x1550b285 (.failContra10 3 2 5 0x194cf242))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c5_g1_ok :
    ∃ ts, checkModelList modelsShard5_c5_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 0 (.triStar 5 1 (.failExc10 4 1 6 0x5532c9185 (.failContra10 4 2 7 0x1461728e342))))),
    (.triStar 4 2 (.triStar 6 2 (.triStar 2 1 (.triStar 3 0 (.triStar 7 2 (.triStar 4 0 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 5 1 (.failExc10 3 1 7 0x1b55344c285 (.failExc10 4 1 6 0x5d640b142 (.erase10 4 2 8 18 3 9 0xa38d21b65449a (.triStar 18 0 (.erase10 3 2 8 24 1 6 0x6123c9202 (.erase10 3 2 9 24 3 4 0x609202 (.triStar 24 0 (.erase10 3 2 9 25 0 5 0x19489202 (.failContra10 4 2 7 0xd51264e248))))))))))))))))))),
    (.triStar 3 0 (.failExc10 2 1 6 0x69944c144 (.failContra10 2 2 9 0x135d44893ca207))),
    (.triStar 6 2 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 0 6 0x65744e143 (.failContra10 2 1 8 0x49a58d20f304)))))
  ], by decide +kernel⟩

private theorem certsShard5_c5_g2_ok :
    ∃ ts, checkModelList modelsShard5_c5_g2 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 0 (.triStar 5 0 (.triStar 6 2 (.triStar 7 0 (.triStar 6 0 (.failExc10 2 0 6 0x65744e143 (.erase10 2 1 8 18 2 9 0x1a59b48f34c248 (.erase10 2 1 9 19 2 8 0x69b4cc3cd248 (.failExc10 3 0 6 0x69840f182 (.failContra10 3 1 7 0x154d22c9207))))))))))),
    (.triStar 6 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x6d24481c5 (.failContra10 2 1 7 0x164d93cc243))))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 0 7 0x1749b40d206 (.failContra10 2 1 6 0x5932c91c3))))),
    (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x6d744d1c3 (.failContra10 2 2 6 0x69640c144))))
  ], by decide +kernel⟩

private theorem certsShard5_c5_g3_ok :
    ∃ ts, checkModelList modelsShard5_c5_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 0 (.triStar 5 2 (.failExc10 3 1 7 0x146d6291302 (.failContra10 3 2 6 0x5532c91c5))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 5 2 (.triStar 6 0 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 1 10 0x55369260b25120c (.failContra10 2 2 6 0x5d438a1c5)))))))),
    (.triStar 2 1 (.triStar 5 1 (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x6d744d1c3 (.erase10 2 1 8 19 3 9 0x164994ce3cc248 (.triStar 19 0 (.erase10 2 1 8 22 3 7 0xf3194d2216 (.erase10 2 1 8 24 2 7 0x1260f396308 (.erase10 2 1 8 25 0 8 0x49364e30f248 (.erase10 2 1 8 25 3 6 0x25948c588 (.triStar 8 2 (.erase10 2 1 9 18 3 5 0x1264e248 (.triStar 9 0 (.erase10 2 1 9 22 2 5 0x164d2248 (.erase10 2 1 9 22 3 4 0x592248 (.triStar 22 0 (.erase10 2 1 9 24 2 5 0xf612248 (.erase10 2 1 12 18 3 5 0x13312248 (.triStar 18 2 (.erase10 2 1 12 19 2 5 0x1348c248 (.erase10 2 1 12 19 3 4 0x4d2308 (.triStar 19 0 (.erase10 2 1 14 18 2 5 0x1648e248 (.erase10 2 1 14 24 2 4 0x60e309 (.erase10 2 1 15 18 0 5 0x133d2248 (.erase10 2 1 15 18 3 4 0x48f38c (.triStar 18 2 (.failExc10 3 0 5 0x1960f382 (.failContra10 3 1 5 0x13489204))))))))))))))))))))))))))))))))),
    (.triStar 6 1 (.triStar 7 2 (.triStar 5 0 (.failExc10 3 0 7 0x164da40f345 (.failContra10 3 2 6 0x61430a1c4)))))
  ], by decide +kernel⟩

private theorem certsShard5_c5_g4_ok :
    ∃ ts, checkModelList modelsShard5_c5_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.triStar 6 0 (.triStar 6 2 (.triStar 7 0 (.failExc10 2 0 9 0x1961648d40f20e (.failContra10 2 2 9 0x175544cc44b24a))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 6 2 (.triStar 2 1 (.triStar 3 0 (.triStar 3 1 (.triStar 4 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 2 7 0x1751338d307 (.erase10 2 0 10 22 2 7 0x1b5903ca184 (.erase10 2 1 9 18 2 7 0x18491248143 (.failExc10 3 2 7 0x18554389207 (.erase10 3 0 11 22 2 7 0x125913cb185 (.failExc10 5 2 7 0x1759244f347 (.erase10 5 0 10 19 2 7 0x154cc289103 (.erase10 5 1 16 20 2 7 0x1a51038b182 (.failExc10 6 2 7 0x1a65244b287 (.erase10 6 0 8 19 2 7 0x144ce3080c2 (.failExc10 7 0 7 0x164cb2883cc (.failContra10 7 1 5 0x14490349))))))))))))))))))))))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1a5d54d138c283 (.failContra10 2 1 6 0x6163cd144))),
    (.triStar 3 0 (.failExc10 2 1 6 0x6163cd144 (.failContra10 2 2 6 0x65440b1c6)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c5` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c5_ok :
    ∃ ts, checkModelList modelsShard5_c5 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c5_g0_ok) certsShard5_c5_g1_ok) certsShard5_c5_g2_ok) certsShard5_c5_g3_ok) certsShard5_c5_g4_ok

end ClassicalSchur.TriangleRamseyFour62
