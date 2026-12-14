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
# Mode-1 refutation certificates, shard 2, part 3 (chunks 6 to 7, 38 models, 235 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c6_g0_ok :
    ∃ ts, checkModelList modelsShard2_c6_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 1 7 0x185c920e305 (.failContra10 2 2 6 0x71b450103))))),
    (.failExc10 3 1 9 0x1c554291253205 (.failContra10 3 2 9 0x1a61748f34c1c4)),
    (.failExc10 3 0 9 0x1649c64b1d0386 (.failContra10 3 1 9 0x174db21129a245)),
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 7 0x1354a247203 (.failContra10 2 1 6 0x5d630b185)))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g1_ok :
    ∃ ts, checkModelList modelsShard2_c6_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 7 0x1354a2481c3 (.failContra10 2 1 6 0x5d630b185))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 8 0x51348a2481c3 (.failContra10 2 1 6 0x5d630b185))))),
    (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 7 0x1354d2c73c4 (.failContra10 2 1 8 0x59960c28e205))))))),
    (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 9 0x125535073cd2c4 (.failContra10 2 1 7 0x1859928e205))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g2_ok :
    ∃ ts, checkModelList modelsShard2_c6_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 2 (.triStar 6 2 (.failExc10 2 0 8 0x55348b1cf344 (.failContra10 2 1 9 0x166585ca38c205))))),
    (.triStar 6 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 7 0x134942481c3 (.failContra10 2 1 6 0x5d630b144))))),
    (.triStar 4 1 (.triStar 5 0 (.failExc10 2 0 9 0x1349550b1cf345 (.failContra10 2 2 7 0x1a6d9411206)))),
    (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 9 0x1455348b1cf345 (.failContra10 2 2 7 0x1c6d1409206))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g3_ok :
    ∃ ts, checkModelList modelsShard2_c6_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 1 (.triStar 3 2 (.triStar 6 2 (.failExc10 2 0 7 0x144d51cd3c5 (.failContra10 2 2 7 0x19691409206)))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 8 0x1cd3d44954c5 (.failContra10 2 2 6 0x25b71a206)))))),
    (.triStar 3 2 (.triStar 6 0 (.triStar 6 2 (.triStar 4 1 (.failExc10 2 0 7 0xd1d45533c5 (.failContra10 2 1 6 0x5d638c284)))))),
    (.triStar 3 2 (.triStar 6 0 (.failExc10 2 0 9 0x1251354d1cf2c5 (.failContra10 2 1 7 0x195d838c284))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g4_ok :
    ∃ ts, checkModelList modelsShard2_c6_g4 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 7 0xd3d5513485 (.failContra10 2 1 9 0x1765858a20e304)))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 8 0x3475544cf485 (.failContra10 2 1 7 0x1858e297304))))),
    (.failExc10 2 0 9 0x144d234b1d53c5 (.failContra10 2 1 9 0x1661764838c284)),
    (.triStar 5 1 (.triStar 4 1 (.triStar 3 1 (.triStar 5 0 (.triStar 6 2 (.failExc10 2 0 7 0x1348d2d43c5 (.failContra10 2 2 6 0x29c6c9686)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g5_ok :
    ∃ ts, checkModelList modelsShard2_c6_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 1 (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 7 0x1454d2d33c5 (.failContra10 2 2 7 0x19691290246)))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 7 0x1455334f2c5 (.failContra10 2 2 7 0x1c69940a246)))))),
    (.triStar 5 2 (.triStar 2 1 (.failExc10 3 0 7 0x1265c1d0344 (.failContra10 3 1 9 0x1b5d368f2ca206)))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 6 1 (.failExc10 3 0 7 0xd1d2696404 (.failContra10 3 1 7 0x1b70f20b286)))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g6_ok :
    ∃ ts, checkModelList modelsShard2_c6_g6 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 2 (.triStar 2 1 (.failExc10 3 0 6 0x3586d5404 (.failContra10 3 1 7 0x1a70f20b286))))),
    (.failExc10 2 1 9 0x1755858a2512c4 (.failContra10 2 2 9 0x1c69b34f319203)),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 9 0x185d654e30b204 (.failContra10 2 2 7 0x1b699450246)))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x185cc2ce204 (.failContra10 2 2 6 0x6da290246))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c6_g7_ok :
    ∃ ts, checkModelList modelsShard2_c6_g7 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 0 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 7 0x154d21d0344 (.failContra10 2 2 7 0x1b65138a245))))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 8 0x4d4490307344 (.failContra10 2 2 7 0x1c69944a245)))))),
    (.triStar 3 1 (.triStar 6 1 (.failExc10 2 0 7 0x134901d4344 (.failContra10 2 2 7 0x1a64e291245)))),
    (.triStar 4 1 (.triStar 3 1 (.triStar 6 1 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 7 0x141d2353404 (.failContra10 2 2 6 0x70e44a245)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c6` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c6_ok :
    ∃ ts, checkModelList modelsShard2_c6 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c6_g0_ok) certsShard2_c6_g1_ok) certsShard2_c6_g2_ok) certsShard2_c6_g3_ok) certsShard2_c6_g4_ok) certsShard2_c6_g5_ok) certsShard2_c6_g6_ok) certsShard2_c6_g7_ok

private theorem certsShard2_c7_g0_ok :
    ∃ ts, checkModelList modelsShard2_c7_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 7 0x1348f1d4344 (.failContra10 2 2 7 0x1a65140a246)))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 7 0x1548f1d3344 (.failContra10 2 2 7 0x1b710251286)))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 0 7 0xf1d4553344 (.failContra10 2 2 7 0x1a6d140a246)))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 9 0x124d454c1cf344 (.failContra10 2 2 7 0x1a6d9411246))))
  ], by decide +kernel⟩

private theorem certsShard2_c7_g1_ok :
    ∃ ts, checkModelList modelsShard2_c7_g1 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 4 1 (.triStar 6 1 (.triStar 2 0 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.triStar 5 2 (.triStar 3 2 (.triStar 6 0 (.triStar 6 2 (.failExc10 5 1 7 0x1a64b1cd211 (.erase10 5 0 9 18 3 5 0x1c48f244 (.triStar 18 2 (.failExc10 2 0 5 0x144d0243 (.erase10 2 1 7 21 0 9 0x195d654e30a1cd (.erase10 2 1 7 21 3 8 0x5d654e34a1cc (.triStar 7 2 (.erase10 2 1 7 22 0 6 0x58e30d287 (.erase10 2 1 7 22 3 7 0x1759538c287 (.triStar 22 2 (.erase10 2 1 7 24 3 8 0x61558c38d287 (.triStar 7 0 (.erase10 2 1 10 21 3 4 0x595287 (.erase10 2 1 10 24 3 5 0x18595287 (.triStar 10 2 (.erase10 2 1 10 25 3 6 0x31958d287 (.erase10 2 1 12 21 3 5 0x16315287 (.erase10 2 1 12 22 3 4 0x58c287 (.triStar 12 0 (.erase10 2 1 13 21 0 6 0x54e34c287 (.erase10 2 1 13 24 0 4 0x61534c (.erase10 2 1 14 22 3 4 0x58e30a (.triStar 14 0 (.erase10 2 1 14 24 2 5 0x1854e307 (.erase10 2 1 14 24 3 4 0x60e347 (.triStar 24 0 (.erase10 2 1 14 25 3 4 0x64e287 (.triStar 25 2 (.failExc10 3 0 6 0x6d530b382 (.failContra10 3 1 6 0x58840f287)))))))))))))))))))))))))))))))))))))))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 2 0 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.triStar 5 2 (.triStar 5 0 (.triStar 6 0 (.triStar 6 2 (.failExc10 3 1 7 0x146101cf288 (.erase10 3 0 11 21 1 7 0x1754e30b102 (.erase10 3 0 11 21 2 6 0x5d538b682 (.erase10 3 0 11 23 3 4 0x5d52c2 (.triStar 11 2 (.failExc10 2 1 9 0x186551cc39734a (.erase10 2 2 11 28 3 6 0x71b68b144 (.triStar 11 0 (.failContra10 3 2 5 0x1c4d1245))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c7` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c7_ok :
    ∃ ts, checkModelList modelsShard2_c7 ts = true :=
  checkModelList_exists_append (certsShard2_c7_g0_ok) certsShard2_c7_g1_ok

end ClassicalSchur.TriangleRamseyFour62
