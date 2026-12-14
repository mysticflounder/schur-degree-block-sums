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
# Mode-1 refutation certificates, shard 3, part 1 (chunks 3 to 5, 78 models, 592 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c3_g0_ok :
    ∃ ts, checkModelList modelsShard3_c3_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 1 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 23 1 6 0x6995d03cd (.erase10 2 2 13 24 0 8 0x65768f40e60d (.erase10 2 2 13 24 3 9 0x195da61140f38d (.triStar 24 1 (.triStar 13 1 (.erase10 2 2 13 25 3 4 0x6585cd (.erase10 2 2 14 23 0 6 0x69740e60d (.erase10 2 2 14 23 3 6 0x38f6995cd (.triStar 23 1 (.erase10 2 2 14 25 3 5 0x173d938d (.triStar 25 0 (.erase10 2 2 15 24 3 6 0x61140f38d (.triStar 15 0 (.failExc10 3 0 5 0x143cd642 (.failContra10 3 1 6 0x61638c185)))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.triStar 3 1 (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 10 0x4d259454a20d2cf (.failContra10 2 1 6 0x61738c185)))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 6 1 (.triStar 4 0 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 2 10 0x6176d968e3513d0)))))))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 7 1 (.triStar 4 1 (.triStar 3 2 (.triStar 6 1 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 2 6 0x6da450103 (.erase10 2 0 8 18 2 10 0x51649354d2ca20f (.erase10 2 0 8 19 1 8 0x51254d3ca213 (.erase10 2 0 8 19 3 9 0x144954cd2cf288 (.triStar 19 2 (.erase10 2 0 8 20 1 7 0x1650f34a2c8 (.erase10 2 0 8 20 3 4 0x513488 (.erase10 2 0 8 22 3 6 0x2ca5164c8 (.erase10 2 0 10 18 1 8 0x5122cd4cf288 (.erase10 2 0 10 18 3 7 0xd554293488 (.triStar 10 2 (.erase10 2 0 10 20 3 4 0x513288 (.triStar 10 1 (.erase10 2 0 11 18 3 6 0x48d3cb288 (.erase10 2 0 11 20 2 7 0x1250f34b288 (.erase10 2 0 11 20 3 4 0x5122c8 (.triStar 11 1 (.triStar 20 1 (.erase10 2 0 13 21 1 4 0x54d2c8 (.failExc10 3 0 5 0x1648b207 (.failContra10 3 2 5 0x1550f342)))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c3_g1_ok :
    ∃ ts, checkModelList modelsShard3_c3_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 2 (.triStar 3 0 (.triStar 5 1 (.triStar 7 1 (.triStar 6 0 (.triStar 6 1 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 1 6 0x59530b1c6 (.erase10 2 2 13 24 3 9 0x1a5d961140f38d (.triStar 24 0 (.erase10 2 2 13 26 3 6 0x3da5ce60d (.erase10 2 2 13 27 0 8 0x5d86d03d138d (.erase10 2 2 14 23 3 8 0x6995d140f38d (.triStar 14 0 (.triStar 23 0 (.erase10 2 2 14 25 0 5 0x193585ce (.erase10 2 2 15 27 1 6 0x6d840f38d (.erase10 2 2 17 25 1 6 0x65741138d (.failExc10 4 0 5 0x1b6513c2 (.failContra10 4 2 6 0x5d2348143)))))))))))))))))))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 5 1 (.triStar 6 0 (.triStar 7 0 (.triStar 6 1 (.triStar 4 0 (.failExc10 2 1 6 0x54c58b1c6 (.failContra10 2 2 8 0x5d96103d138d))))))))),
    (.triStar 5 1 (.triStar 5 2 (.failExc10 4 0 6 0x69444f1c6 (.failContra10 4 2 6 0x61338d0c2)))),
    (.triStar 5 2 (.triStar 7 1 (.triStar 6 2 (.triStar 7 2 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1250f20d2c5 (.failContra10 2 1 5 0x185ce303))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c3_g2_ok :
    ∃ ts, checkModelList modelsShard3_c3_g2 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.triStar 7 2 (.triStar 2 1 (.triStar 4 2 (.failExc10 3 0 7 0x135d120e305 (.failContra10 3 1 5 0x1448d2c2)))))))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x513289103 (.failContra10 2 1 6 0x59530b1c6)))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x513289103 (.failContra10 2 1 6 0x59530b1c6)))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 7 0x1251320f345 (.failContra10 2 1 7 0x1859938a246))))))
  ], by decide +kernel⟩

private theorem certsShard3_c3_g3_ok :
    ∃ ts, checkModelList modelsShard3_c3_g3 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 6 1 (.triStar 7 2 (.triStar 7 0 (.failExc10 2 0 5 0xb4933c5 (.failContra10 2 1 6 0x5d638c286)))))),
    (.triStar 4 1 (.triStar 5 1 (.failExc10 3 0 7 0x1359020e2c7 (.failContra10 3 1 6 0x551185102)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 2 1 (.failExc10 3 0 7 0x155903882c7 (.failContra10 3 1 6 0x4d1185102))))),
    (.triStar 4 1 (.triStar 5 1 (.failExc10 3 0 8 0x4974d020e2c7 (.failContra10 3 1 6 0x511185102))))
  ], by decide +kernel⟩

private theorem certsShard3_c3_g4_ok :
    ∃ ts, checkModelList modelsShard3_c3_g4 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 0 (.triStar 6 1 (.triStar 4 0 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 1 6 0x59530b1c6 (.failContra10 2 2 10 0x6d96176913ce350)))))))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 8 0x51349020e2c7 (.failContra10 2 1 6 0x5d644a143))))),
    (.triStar 7 0 (.triStar 7 1 (.triStar 5 2 (.failExc10 4 0 7 0x1b59544c2c2 (.failContra10 4 1 6 0x5d2348183))))),
    (.triStar 2 2 (.triStar 7 0 (.triStar 6 1 (.triStar 6 2 (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.triStar 5 1 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 23 1 10 0x6d761a65140e34f (.erase10 2 2 13 24 0 8 0x5da6503ce358 (.erase10 2 2 13 24 3 9 0x1769961140f38d (.triStar 24 1 (.erase10 2 2 13 25 3 4 0x6585cd (.erase10 2 2 14 23 0 8 0x5d961140f38d (.erase10 2 2 14 23 3 6 0x3ce6995cd (.triStar 14 1 (.failExc10 3 0 5 0x1754d2c2 (.failContra10 3 1 7 0x1651230a205))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c3_g5_ok :
    ∃ ts, checkModelList modelsShard3_c3_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251520f346 (.failContra10 2 1 6 0x5d630a143)))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1449320f346 (.failContra10 2 1 6 0x5ca60c143))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c3` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c3_ok :
    ∃ ts, checkModelList modelsShard3_c3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c3_g0_ok) certsShard3_c3_g1_ok) certsShard3_c3_g2_ok) certsShard3_c3_g3_ok) certsShard3_c3_g4_ok) certsShard3_c3_g5_ok

private theorem certsShard3_c4_g0_ok :
    ∃ ts, checkModelList modelsShard3_c4_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 7 0x144d520d3c6 (.failContra10 2 1 6 0x61730a143)))),
    (.triStar 7 0 (.triStar 6 2 (.triStar 7 1 (.triStar 2 0 (.triStar 5 0 (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.triStar 4 0 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 23 1 10 0x6985db65044e34f (.erase10 2 2 13 24 1 8 0x6976513ce60d (.erase10 2 2 13 24 3 8 0x6976513ce60d (.erase10 2 2 13 25 1 7 0x1b65844f38d (.erase10 2 2 13 26 3 8 0x5da61140f38d (.erase10 2 2 13 27 0 8 0x5db6103d138d (.erase10 2 2 13 27 3 6 0x41b64e60d (.erase10 2 2 14 23 1 6 0x5db44f38d (.erase10 2 2 14 23 3 8 0x69765140f38d (.erase10 2 2 15 23 1 5 0x183d738d (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 7 0x1651230a205)))))))))))))))))))))),
    (.triStar 6 0 (.failExc10 2 0 9 0x1349550b20f346 (.failContra10 2 2 6 0x6994491c4))),
    (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 9 0x1251354d20f2c6 (.failContra10 2 1 8 0x59960c24e285))))
  ], by decide +kernel⟩

private theorem certsShard3_c4_g1_ok :
    ∃ ts, checkModelList modelsShard3_c4_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 6 1 (.failExc10 2 0 6 0x512288103 (.failContra10 2 1 6 0x59530b185)))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 3 1 (.triStar 4 0 (.triStar 5 2 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 23 3 9 0x1865a5cf45038d (.erase10 2 2 13 25 3 7 0xe41a5d960d (.erase10 2 2 14 24 3 8 0x6576103d134e (.erase10 2 2 15 26 0 7 0x1761a40f38d (.erase10 2 2 15 27 0 7 0x176d840f38d (.erase10 2 2 16 27 0 8 0x6176d140f38d (.failExc10 3 0 7 0x1959544c2c2 (.failContra10 3 2 5 0x1b6903c4)))))))))))))))),
    (.triStar 3 0 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 0 7 0x155133cd2c6 (.failContra10 2 1 6 0x5d638c144))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 3 2 (.triStar 4 1 (.triStar 3 1 (.failExc10 2 0 6 0x5532cf346 (.failContra10 2 1 6 0x5d638c144)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c4_g2_ok :
    ∃ ts, checkModelList modelsShard3_c4_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 7 0 (.triStar 6 1 (.triStar 2 0 (.triStar 4 0 (.triStar 5 1 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 1 6 0x59530b185 (.erase10 2 2 13 23 1 10 0x65b5d868f44e350 (.erase10 2 2 13 24 0 8 0x65768f40e358 (.erase10 2 2 13 24 3 9 0x195da6113d038d (.triStar 24 1 (.triStar 13 1 (.erase10 2 2 13 25 0 7 0x1b6503ce44d (.erase10 2 2 13 25 3 4 0x6585cd (.erase10 2 2 14 23 0 8 0x65744f61038d (.erase10 2 2 14 23 3 7 0xf6993985cd (.triStar 14 1 (.triStar 23 1 (.erase10 2 2 14 25 3 4 0x65838d (.erase10 2 2 15 23 0 4 0x60f5cd (.erase10 2 2 15 23 3 4 0x5cf38d (.erase10 2 2 16 25 0 4 0x65740f (.erase10 2 2 17 25 1 5 0x195d13cd (.erase10 2 2 17 25 3 4 0x65140e (.triStar 25 0 (.failExc10 3 0 5 0x1a610382 (.failContra10 3 1 7 0x144d12ca245))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 5 2 (.triStar 6 2 (.triStar 3 0 (.triStar 3 2 (.triStar 4 2 (.triStar 5 0 (.failExc10 4 0 9 0x125176cd210305 (.erase10 4 1 10 21 0 7 0x1354f2ca1c2 (.failExc10 6 0 6 0x69744c0c2 (.failContra10 6 1 9 0x1649560a2483ce))))))))))),
    (.triStar 2 0 (.triStar 3 2 (.triStar 6 1 (.triStar 6 2 (.triStar 3 1 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 1 6 0x6173491c6 (.erase10 2 0 8 18 2 6 0x554491388 (.erase10 2 0 8 19 1 8 0x51254e44b4c8 (.erase10 2 0 8 19 3 9 0x144954cc44e2c8 (.triStar 19 2 (.triStar 8 2 (.erase10 2 0 8 20 3 4 0x513488 (.erase10 2 0 11 18 1 6 0x55244b4c8 (.erase10 2 0 11 18 3 6 0x2ce554488 (.triStar 18 2 (.erase10 2 0 14 18 3 4 0x48e2c8 (.failExc10 3 0 5 0x1448e206 (.failContra10 3 1 5 0x154d12c2)))))))))))))))))))),
    (.triStar 6 0 (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 7 0x1455334f2c6 (.failContra10 2 2 6 0x69944a1c3)))))
  ], by decide +kernel⟩

private theorem certsShard3_c4_g3_ok :
    ∃ ts, checkModelList modelsShard3_c4_g3 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 1 6 0x6573491c6 (.failContra10 2 2 6 0x6da40f103)))),
    (.triStar 5 2 (.triStar 6 1 (.failExc10 2 0 7 0x13494289203 (.failContra10 2 1 6 0x58c1c6144)))),
    (.triStar 7 0 (.triStar 7 1 (.triStar 2 1 (.failExc10 3 0 8 0x49a5ce211304 (.failContra10 3 1 6 0x614349182))))),
    (.triStar 3 2 (.triStar 7 0 (.failExc10 2 0 6 0x5133cd184 (.failContra10 2 1 7 0x1859738c2c5))))
  ], by decide +kernel⟩

private theorem certsShard3_c4_g4_ok :
    ∃ ts, checkModelList modelsShard3_c4_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 1 7 0x1755838b245 (.failContra10 2 2 6 0x69944a1c3))))),
    (.triStar 3 2 (.failExc10 2 0 9 0x1255350844e304 (.failContra10 2 1 6 0x6163491c6))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x13495289203 (.failContra10 2 1 6 0x58c1c6144)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 4 1 (.failExc10 2 0 7 0x134882ca243 (.failContra10 2 1 6 0x58c1c6144)))))
  ], by decide +kernel⟩

private theorem certsShard3_c4_g5_ok :
    ∃ ts, checkModelList modelsShard3_c4_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x512289203 (.failContra10 2 1 6 0x58c1c6144))))),
    (.triStar 4 1 (.triStar 4 2 (.triStar 6 2 (.failExc10 3 0 8 0x4964d020d305 (.failContra10 3 1 6 0x6543cb1c2))))),
    (.triStar 4 1 (.triStar 6 2 (.failExc10 3 0 8 0x552610308345 (.failContra10 3 2 6 0x5d338a182)))),
    (.triStar 6 1 (.triStar 4 0 (.triStar 6 2 (.failExc10 5 0 6 0x5d238b103 (.failContra10 5 1 7 0x185193d0242)))))
  ], by decide +kernel⟩

private theorem certsShard3_c4_g6_ok :
    ∃ ts, checkModelList modelsShard3_c4_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 0 (.triStar 7 1 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d148f1c5 (.failContra10 2 2 7 0x1968e349284))))))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d244f1c5 (.failContra10 2 2 7 0x1a61b38a244)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c4` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c4_ok :
    ∃ ts, checkModelList modelsShard3_c4 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c4_g0_ok) certsShard3_c4_g1_ok) certsShard3_c4_g2_ok) certsShard3_c4_g3_ok) certsShard3_c4_g4_ok) certsShard3_c4_g5_ok) certsShard3_c4_g6_ok

private theorem certsShard3_c5_g0_ok :
    ∃ ts, checkModelList modelsShard3_c5_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4914cf1c5 (.failContra10 2 2 6 0x61938a244)))))),
    (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 7 0x13494289203 (.failContra10 2 1 6 0x58c1c6144)))),
    (.triStar 4 0 (.failExc10 2 0 9 0x124d454c20f345 (.failContra10 2 1 6 0x5d638b183))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 8 0x4944cc20f345 (.failContra10 2 1 5 0x1758e2c3)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g1_ok :
    ∃ ts, checkModelList modelsShard3_c5_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 0 7 0xf2144d2345 (.failContra10 2 1 6 0x5d638b183))))),
    (.triStar 5 2 (.triStar 3 1 (.triStar 6 1 (.triStar 3 2 (.triStar 6 2 (.triStar 7 2 (.failExc10 2 0 7 0x1250f308345 (.failContra10 2 1 5 0x1858e2c4)))))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 5 0 (.failExc10 3 0 6 0x6d840e1c5 (.failContra10 3 1 7 0x1a4d944c284))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 5 0 (.failExc10 3 0 6 0x5d440e1c5 (.failContra10 3 1 6 0x65b44c284)))))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g2_ok :
    ∃ ts, checkModelList modelsShard3_c5_g2 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 7 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x12513311386 (.failContra10 2 1 6 0x5d63491c5)))))),
    (.triStar 3 2 (.triStar 5 1 (.triStar 3 1 (.failExc10 2 0 8 0x4944d120e306 (.failContra10 2 1 6 0x5d63491c5))))),
    (.triStar 3 2 (.failExc10 2 0 9 0x1349550c20f345 (.failContra10 2 1 6 0x616389184))),
    (.triStar 6 2 (.failExc10 2 0 6 0x4d240e1c5 (.failContra10 2 1 9 0x1561758b44c284)))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g3_ok :
    ∃ ts, checkModelList modelsShard3_c5_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 6 0 (.triStar 6 2 (.triStar 7 0 (.triStar 7 2 (.failExc10 2 0 9 0x1551348c2ca248 (.failContra10 2 2 9 0x1a6585d140f34e))))))))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 6 2 (.failExc10 2 0 8 0x51354c20b289 (.failContra10 2 2 7 0x1765a40f34e))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 8 0x51354a24c2c8 (.failContra10 2 2 7 0x1765a45038d))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 8 0x4d448c2c9288 (.failContra10 2 2 7 0x1a61735138f)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g4_ok :
    ∃ ts, checkModelList modelsShard3_c5_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 8 0x4d448b288309 (.failContra10 2 2 7 0x1a61738f351))))))),
    (.triStar 3 1 (.triStar 5 1 (.triStar 7 1 (.triStar 2 0 (.triStar 4 0 (.triStar 5 2 (.triStar 7 0 (.triStar 6 2 (.triStar 5 0 (.failExc10 2 2 7 0x1a658450287 (.failExc10 3 0 6 0x655409102 (.erase10 3 1 8 18 2 10 0x4985d650e30a20d (.erase10 2 0 13 19 1 7 0x124cf348143 (.erase10 3 1 8 20 2 9 0x1261650c38d288 (.erase10 2 0 8 19 3 6 0x513488143 (.triStar 8 2 (.erase10 2 0 13 18 3 4 0x4d2345 (.failContra10 3 1 9 0x1759238c29420d)))))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x51240e1c5 (.failContra10 2 2 7 0x1b64f34c246)))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 6 0x51240e1c5 (.failContra10 2 2 7 0x1b6583cc246)))))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g5_ok :
    ∃ ts, checkModelList modelsShard3_c5_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 1 (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 5 0x13490385 (.failContra10 2 2 7 0x1868d3cc246))))))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 5 1 (.triStar 6 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 5 0x134913c4 (.failContra10 2 2 6 0x619389283)))))))),
    (.triStar 7 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 0 (.triStar 3 2 (.failExc10 2 0 5 0x134913c4 (.failContra10 2 2 6 0x61934a243))))))),
    (.triStar 6 1 (.triStar 7 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d244f1c4 (.failContra10 2 2 7 0x1a61b34a243)))))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g6_ok :
    ∃ ts, checkModelList modelsShard3_c5_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x488185103 (.failContra10 2 2 7 0x1961a40f387)))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 3 0 (.triStar 6 0 (.triStar 5 2 (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 9 0x164d550d30b24a))))))))),
    (.triStar 4 0 (.triStar 7 1 (.failExc10 3 1 6 0x65534b1c2 (.failContra10 3 2 6 0x6d440f185)))),
    (.triStar 5 1 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 7 0x1755434b286)))))
  ], by decide +kernel⟩

private theorem certsShard3_c5_g7_ok :
    ∃ ts, checkModelList modelsShard3_c5_g7 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 0 (.triStar 4 2 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x4c9488103 (.failContra10 2 1 5 0x142d6286))))))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x4894c8103 (.failContra10 2 1 6 0x55434b286))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c5` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c5_ok :
    ∃ ts, checkModelList modelsShard3_c5 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c5_g0_ok) certsShard3_c5_g1_ok) certsShard3_c5_g2_ok) certsShard3_c5_g3_ok) certsShard3_c5_g4_ok) certsShard3_c5_g5_ok) certsShard3_c5_g6_ok) certsShard3_c5_g7_ok

end ClassicalSchur.TriangleRamseyFour62
