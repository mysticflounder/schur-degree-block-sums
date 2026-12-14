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
# Mode-1 refutation certificates, shard 3, part 10 (chunks 24 to 25, 64 models, 378 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c24_g0_ok :
    ∃ ts, checkModelList modelsShard3_c24_g0 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.triStar 8 1 (.triStar 2 1 (.triStar 7 1 (.triStar 7 2 (.triStar 8 2 (.triStar 4 2 (.failExc10 2 1 6 0x5d638c143 (.erase10 2 0 9 18 2 6 0x4d23c9506 (.erase10 2 0 9 19 3 4 0x4d2248 (.erase10 2 0 11 19 2 6 0x4cf2c9206 (.failExc10 3 0 4 0x4cd2c9 (.failContra10 3 2 7 0x145ca40f305)))))))))))))),
    (.triStar 4 2 (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 7 1 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 1 7 0x1859738d305 (.failContra10 2 2 6 0x699450103))))),
    (.triStar 6 0 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1a61744f388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g1_ok :
    ∃ ts, checkModelList modelsShard3_c24_g1 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 5 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 7 0x1551634c2c3))))),
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x5132ca103 (.failContra10 2 1 6 0x59534c1c5)))),
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x5132ca103 (.failContra10 2 1 6 0x59534c1c5)))),
    (.triStar 7 1 (.triStar 6 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 2 6 0x699450103))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g2_ok :
    ∃ ts, checkModelList modelsShard3_c24_g2 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 8 2 (.failExc10 2 0 7 0x1549444d245 (.failContra10 2 1 6 0x58a207183)))),
    (.triStar 5 2 (.triStar 6 0 (.triStar 7 2 (.triStar 4 1 (.triStar 3 2 (.triStar 8 2 (.failExc10 2 0 5 0x144cb243 (.failContra10 2 1 5 0x1654d305)))))))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 3 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x186573d0388))))),
    (.triStar 6 1 (.triStar 8 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 7 0x1759438c284)))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g3_ok :
    ∃ ts, checkModelList modelsShard3_c24_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x144d244e245 (.failContra10 2 1 6 0x58a207183)))),
    (.triStar 7 0 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 7 0x1a61744f388))))),
    (.triStar 3 0 (.triStar 7 1 (.triStar 4 0 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 8 0x6576103d1388))))),
    (.triStar 8 1 (.triStar 3 2 (.triStar 2 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 2 6 0x65844a1c4 (.erase10 2 0 9 19 1 7 0x144cf309206 (.erase10 2 0 12 18 1 7 0x1448f309206 (.failExc10 3 0 7 0x1549338d24c (.failContra10 3 1 6 0x60a207182))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g4_ok :
    ∃ ts, checkModelList modelsShard3_c24_g4 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 1 8 0x5585cd28e2c5 (.failContra10 2 2 6 0x699450103))))),
    (.triStar 6 1 (.triStar 7 0 (.triStar 3 0 (.failExc10 2 1 6 0x59534c185 (.failContra10 2 2 7 0x186573d0388))))),
    (.triStar 8 1 (.triStar 2 2 (.triStar 6 0 (.failExc10 3 1 7 0x194d844c2c5 (.failContra10 3 2 6 0x5943cd102))))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 8 1 (.triStar 3 1 (.triStar 7 1 (.triStar 4 2 (.triStar 6 2 (.triStar 8 2 (.failExc10 2 1 6 0x5ca207183 (.erase10 2 0 9 19 1 8 0x51254e44c4c9 (.erase10 2 0 9 19 3 8 0x5124d134e309 (.triStar 9 2 (.erase10 2 0 9 20 3 7 0x144cd44e309 (.erase10 2 0 12 18 1 6 0x55244c4c9 (.erase10 2 0 12 18 3 7 0x1449334e309 (.triStar 18 2 (.erase10 2 0 14 18 3 4 0x48e309 (.failExc10 3 0 5 0x1448e246 (.failContra10 3 1 5 0x154d1302)))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g5_ok :
    ∃ ts, checkModelList modelsShard3_c24_g5 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 0 (.failExc10 3 1 6 0x69840b184 (.failContra10 3 2 6 0x5d338c202)))),
    (.triStar 5 1 (.triStar 6 0 (.failExc10 2 1 6 0x6172ca207 (.failContra10 2 2 6 0x69940f103)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 4 1 (.triStar 8 2 (.failExc10 2 0 6 0x51224b283 (.failContra10 2 1 6 0x58d1c6144)))))),
    (.triStar 5 1 (.triStar 8 2 (.failExc10 2 0 7 0x144d22ca243 (.failContra10 2 1 6 0x58d1c6144))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g6_ok :
    ∃ ts, checkModelList modelsShard3_c24_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d23c9204 (.failContra10 2 1 7 0x1651738c285))))),
    (.triStar 6 0 (.triStar 7 1 (.triStar 8 2 (.failExc10 2 0 7 0x1549444d244 (.failContra10 2 1 6 0x5d62ca207))))),
    (.triStar 7 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 1 6 0x54b591103 (.failContra10 2 2 7 0x185cd30f288))))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 6 0 (.failExc10 2 1 6 0x59544b103 (.failContra10 2 2 7 0x196173cd288)))))
  ], by decide +kernel⟩

private theorem certsShard3_c24_g7_ok :
    ∃ ts, checkModelList modelsShard3_c24_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 7 0x155123cd248 (.failContra10 2 1 6 0x61638a185))))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x59534c1c6 (.failContra10 2 2 8 0x5d86513903c8))))),
    (.triStar 4 2 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 7 0x1551234f248 (.failContra10 2 1 6 0x5d638a185))))),
    (.triStar 6 0 (.triStar 8 0 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 0 6 0x51240e347 (.failContra10 2 1 5 0x175912c3)))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c24` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c24_ok :
    ∃ ts, checkModelList modelsShard3_c24 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c24_g0_ok) certsShard3_c24_g1_ok) certsShard3_c24_g2_ok) certsShard3_c24_g3_ok) certsShard3_c24_g4_ok) certsShard3_c24_g5_ok) certsShard3_c24_g6_ok) certsShard3_c24_g7_ok

private theorem certsShard3_c25_g0_ok :
    ∃ ts, checkModelList modelsShard3_c25_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 0 7 0x144d240e347 (.failContra10 2 1 6 0x5d644b103))))),
    (.triStar 6 0 (.triStar 8 0 (.triStar 5 1 (.triStar 4 0 (.triStar 3 1 (.triStar 8 2 (.triStar 5 2 (.failExc10 2 0 7 0x14490353247 (.failContra10 2 1 5 0x175912c3))))))))),
    (.triStar 7 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 1 7 0x1859538b286 (.failContra10 2 2 6 0x699450103))))),
    (.triStar 6 2 (.triStar 5 1 (.triStar 3 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1961740f388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g1_ok :
    ∃ ts, checkModelList modelsShard3_c25_g1 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 2 0 (.triStar 2 2 (.triStar 4 2 (.triStar 8 2 (.triStar 5 0 (.triStar 6 0 (.failExc10 3 0 6 0x69740e1c5 (.failContra10 3 1 9 0x154d958b44c28d))))))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 8 0 (.failExc10 2 1 5 0x1758e344 (.failContra10 2 2 5 0x19611403)))))))),
    (.triStar 5 1 (.triStar 8 2 (.failExc10 2 0 7 0x1349438c246 (.failContra10 2 1 6 0x58a207143)))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 7 0x1448944e306 (.failContra10 2 1 6 0x58a207143)))))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g2_ok :
    ∃ ts, checkModelList modelsShard3_c25_g2 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 5 1 (.triStar 6 2 (.triStar 4 1 (.triStar 8 1 (.failExc10 2 0 5 0x13490385 (.failContra10 2 2 5 0x1a64f306))))))),
    (.triStar 2 1 (.triStar 8 2 (.triStar 5 2 (.failExc10 3 0 7 0x1655444d247 (.failContra10 3 1 6 0x69340c182))))),
    (.triStar 4 0 (.triStar 2 1 (.triStar 6 2 (.triStar 8 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d240e1c5 (.erase10 2 1 11 21 3 5 0x1754d2c3 (.erase10 2 1 17 21 2 6 0x55134b103 (.failExc10 3 0 6 0x54f44d247 (.failContra10 3 1 6 0x61240c182)))))))))),
    (.triStar 3 2 (.triStar 8 0 (.triStar 6 2 (.failExc10 2 0 6 0x51240e1c5 (.failContra10 2 1 6 0x54c44d2c4)))))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g3_ok :
    ∃ ts, checkModelList modelsShard3_c25_g3 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 8 0 (.triStar 6 2 (.failExc10 2 0 6 0x51240e1c5 (.failContra10 2 1 7 0x1759544d2c4))))),
    (.triStar 5 2 (.triStar 8 1 (.triStar 6 2 (.triStar 3 2 (.triStar 7 2 (.failExc10 2 0 5 0x144cf345 (.failContra10 2 1 5 0x1754e304))))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 8 0 (.failExc10 3 0 6 0x69740e1c5 (.failContra10 3 1 7 0x194d844d2c4))))),
    (.triStar 6 2 (.failExc10 2 0 6 0x4d240e1c5 (.failContra10 2 1 9 0x185d655134c2c4)))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g4_ok :
    ∃ ts, checkModelList modelsShard3_c25_g4 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 5 1 (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 5 0x134913c4 (.failContra10 2 2 6 0x64e60b203)))))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d244f1c4 (.failContra10 2 2 6 0x65838b203)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x489185103 (.failContra10 2 2 6 0x69844f207))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 6 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 9 0x1359550e34c28b)))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g5_ok :
    ∃ ts, checkModelList modelsShard3_c25_g5 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 7 0x124d524c287 (.failContra10 2 1 6 0x5d634b203))))),
    (.triStar 5 1 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 7 0x1755438c2c6))))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 7 2 (.triStar 8 2 (.triStar 4 0 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x55438d2c6))))))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 7 2 (.triStar 8 2 (.triStar 3 0 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x55438c2c6))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g6_ok :
    ∃ ts, checkModelList modelsShard3_c25_g6 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 7 2 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 7 0x1755438c2c6))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 8 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 7 0x1655438d306))))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 4 0 (.triStar 5 1 (.triStar 3 0 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 7 0x1650e3152c6))))))))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 4 0 (.triStar 5 1 (.triStar 5 0 (.triStar 8 2 (.triStar 4 2 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 7 0x1650b355386)))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c25_g7_ok :
    ∃ ts, checkModelList modelsShard3_c25_g7 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 7 0x1655434c2c6))))),
    (.triStar 7 2 (.triStar 5 2 (.triStar 6 1 (.failExc10 3 0 7 0x1a49440c248 (.failContra10 3 1 6 0x65544a184))))),
    (.triStar 5 1 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 7 0x1751638d2c6))))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 1 9 0x1759550e34c2c6)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c25` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c25_ok :
    ∃ ts, checkModelList modelsShard3_c25 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c25_g0_ok) certsShard3_c25_g1_ok) certsShard3_c25_g2_ok) certsShard3_c25_g3_ok) certsShard3_c25_g4_ok) certsShard3_c25_g5_ok) certsShard3_c25_g6_ok) certsShard3_c25_g7_ok

end ClassicalSchur.TriangleRamseyFour62
