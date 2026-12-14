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
# Mode-1 refutation certificates, shard 3, part 0 (chunks 0 to 2, 72 models, 573 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c0_g0_ok :
    ∃ ts, checkModelList modelsShard3_c0_g0 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 1 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 9 0x1349654c2c840e (.failContra10 2 1 6 0x6115ca143)))))))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 4 2 (.triStar 4 1 (.triStar 5 1 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 1 6 0x61744a143 (.erase10 2 0 8 18 1 9 0x1551349038c2c8 (.erase10 2 0 8 18 3 9 0x1651348c40e2c8 (.triStar 18 2 (.triStar 8 2 (.erase10 2 0 8 19 3 8 0x51348c38b408 (.erase10 2 0 8 21 3 6 0x30b4d5488 (.erase10 2 0 11 19 3 4 0x4d22c8 (.erase10 2 0 11 20 2 5 0x143932c8 (.erase10 2 0 11 22 1 8 0x59348c40e2c8 (.erase10 2 0 11 22 3 5 0x165132c8 (.triStar 11 2 (.erase10 2 0 12 22 3 6 0x58e40c2c8 (.failExc10 3 0 5 0x1654c206 (.failContra10 3 1 5 0x144902c2)))))))))))))))))))))),
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 6 0x59530b1c6)))),
    (.triStar 6 2 (.triStar 7 2 (.triStar 5 0 (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 4 0x50b287))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c0_g1_ok :
    ∃ ts, checkModelList modelsShard3_c0_g1 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 7 2 (.triStar 5 0 (.triStar 5 1 (.triStar 4 0 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 4 0x58c286))))))))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 6 0x59530b1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59530b1c6)))),
    (.triStar 5 1 (.triStar 2 0 (.failExc10 3 0 6 0x6543ca182 (.failContra10 3 2 7 0x1a4d640c244))))
  ], by decide +kernel⟩

private theorem certsShard3_c0_g2_ok :
    ∃ ts, checkModelList modelsShard3_c0_g2 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 8 0x49350f20d286 (.failContra10 2 1 6 0x5d638b143))))),
    (.triStar 4 1 (.triStar 4 0 (.triStar 7 2 (.triStar 5 0 (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 7 0x154cf288346 (.failContra10 2 1 5 0x1758e2c3)))))))),
    (.triStar 7 2 (.triStar 5 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 6 0x4883cd286 (.failContra10 2 1 6 0x5d638b143)))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 6 0x59430b1c6)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c0_g3_ok :
    ∃ ts, checkModelList modelsShard3_c0_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59530b1c6)))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 6 0x59430b1c6))))))),
    (.triStar 3 0 (.triStar 7 2 (.triStar 5 1 (.triStar 7 1 (.triStar 7 0 (.triStar 5 2 (.triStar 4 1 (.failExc10 2 0 8 0x49350f20d286 (.erase10 2 1 11 22 2 7 0x1858e2c91c5 (.failExc10 3 0 7 0x126d8210386 (.failContra10 3 1 6 0x6962d1244))))))))))),
    (.triStar 2 2 (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 4 2 (.triStar 6 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x59530b1c6 (.erase10 2 2 13 24 0 9 0x1b6195d03913cd (.erase10 2 2 13 25 1 7 0x185d13993cd (.erase10 2 2 13 27 0 7 0x176d93913cd (.erase10 2 2 14 23 0 9 0x186995d140f38d (.erase10 2 2 14 24 0 6 0x3d961738d (.erase10 2 2 14 27 1 5 0xf6d738d (.erase10 2 2 14 27 3 5 0xf6d738d (.triStar 27 0 (.erase10 2 2 15 23 1 5 0x183d738d (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 6 0x55238b207))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c0_g4_ok :
    ∃ ts, checkModelList modelsShard3_c0_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 1 (.triStar 4 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x54b58c1c6 (.failContra10 2 2 9 0x195da6103913cd))))))),
    (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 6 2 (.triStar 2 0 (.triStar 2 1 (.triStar 3 0 (.triStar 3 1 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 5 2 (.failExc10 2 2 7 0x1a65844c244 (.erase10 2 1 14 21 2 7 0x1654e2ca1c3 (.failExc10 3 2 7 0x165543cb284 (.erase10 3 1 9 19 2 7 0x194cd309182 (.failExc10 4 2 6 0x5d338d0c2 (.erase10 4 0 8 18 2 6 0x6944913c8 (.erase10 4 0 8 22 3 9 0x1269458c44f2c8 (.erase10 4 0 8 25 3 8 0x5946513cc2c8 (.erase10 4 0 11 18 3 8 0x6965113c82d2 (.erase10 4 0 11 25 1 5 0x1264c2c8 (.erase10 4 0 11 25 3 7 0x1465120f30b (.erase10 4 0 12 18 3 7 0x164913cc2c8 (.erase10 4 0 12 22 1 5 0x1258c2c8 (.erase10 4 0 12 22 3 5 0x1258c2c8 (.erase10 4 1 9 21 2 7 0x1b5502891c6 (.failExc10 5 0 5 0x1958c2c2 (.failContra10 5 1 8 0x4954ce24a20d))))))))))))))))))))))))))))))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 6 2 (.triStar 6 1 (.triStar 7 1 (.triStar 3 0 (.triStar 4 1 (.failExc10 2 1 6 0x59530b1c6 (.erase10 2 2 13 23 0 10 0x69b65761140f34e (.erase10 2 2 13 24 0 8 0x6995d03ce358 (.erase10 2 2 13 25 1 7 0x1761944f38d (.erase10 2 2 14 23 0 8 0x40f69961738d (.erase10 2 2 15 23 1 5 0x183d738d (.erase10 2 2 15 27 3 7 0x186d744f38d (.erase10 2 2 16 25 3 6 0x5d94503cd (.erase10 2 2 17 25 3 6 0x65038d44f (.failExc10 4 0 5 0x1b6513c2 (.failContra10 4 1 6 0x69440a1c3)))))))))))))))))),
    (.triStar 4 0 (.triStar 3 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 6 0x59530b1c6 (.failContra10 2 2 6 0x3915d961a)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c0_g5_ok :
    ∃ ts, checkModelList modelsShard3_c0_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd185 (.failContra10 2 1 7 0x1859538a247)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c0` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c0_ok :
    ∃ ts, checkModelList modelsShard3_c0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c0_g0_ok) certsShard3_c0_g1_ok) certsShard3_c0_g2_ok) certsShard3_c0_g3_ok) certsShard3_c0_g4_ok) certsShard3_c0_g5_ok

private theorem certsShard3_c1_g0_ok :
    ∃ ts, checkModelList modelsShard3_c1_g0 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x595309183 (.failContra10 2 2 7 0x1961b40b284)))),
    (.triStar 5 0 (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 2 1 (.triStar 5 1 (.failExc10 2 1 6 0x59530b1c6 (.erase10 2 0 8 19 1 7 0x144ca248103 (.erase10 2 0 9 18 1 7 0x1448a248103 (.erase10 2 2 13 24 0 8 0x6995d03ce358 (.erase10 2 2 14 23 0 8 0x40f69961738d (.failExc10 5 0 7 0x154d230b209 (.failContra10 5 1 5 0x185ce342)))))))))))))))),
    (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd185 (.failContra10 2 1 6 0x5952c91c4)))),
    (.triStar 5 0 (.triStar 7 2 (.triStar 4 2 (.triStar 6 0 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 0 7 0x13554210386 (.failContra10 2 1 5 0x17591283))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c1_g1_ok :
    ∃ ts, checkModelList modelsShard3_c1_g1 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x154d2210386 (.failContra10 2 1 6 0x61744a143))))),
    (.triStar 7 2 (.triStar 4 2 (.triStar 6 0 (.triStar 3 1 (.failExc10 2 0 6 0x413554386 (.failContra10 2 1 4 0x6112c3)))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.triStar 7 1 (.triStar 6 1 (.failExc10 2 1 6 0x59530b1c5 (.erase10 2 2 13 23 0 8 0x69864f44e357 (.erase10 2 2 13 23 1 8 0x6d95d044f34e (.erase10 2 2 13 24 0 8 0x69864f44e357 (.erase10 2 2 13 25 3 9 0x1a6195d03d138d (.erase10 2 2 13 27 1 8 0x6176d140f38d (.erase10 2 2 13 27 3 4 0x6d95cd (.triStar 27 0 (.erase10 2 2 14 24 0 7 0x186513db38d (.erase10 2 2 14 24 1 4 0x6d838d (.erase10 2 2 14 25 1 5 0x1961738d (.erase10 2 2 15 23 0 6 0x6115cf38d (.erase10 2 2 15 24 1 5 0x185cf38d (.erase10 2 2 15 24 3 5 0x185cf38d (.triStar 15 0 (.erase10 2 2 16 23 0 4 0x5d038d (.erase10 2 2 16 23 1 6 0x5d140f38d (.erase10 2 2 17 23 1 4 0x5d140d (.failExc10 3 0 5 0x195d1382 (.failContra10 3 1 5 0x1848d206)))))))))))))))))))))))))))),
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x512288103 (.failContra10 2 1 6 0x59530b1c5))))
  ], by decide +kernel⟩

private theorem certsShard3_c1_g2_ok :
    ∃ ts, checkModelList modelsShard3_c1_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x512288103 (.failContra10 2 1 6 0x58c54b1c5)))),
    (.triStar 4 1 (.triStar 6 2 (.triStar 2 0 (.triStar 3 2 (.triStar 5 0 (.triStar 7 0 (.failExc10 2 1 6 0x59530b1c5 (.failExc10 4 0 6 0x69840d1c5 (.erase10 4 1 8 18 2 10 0x49b5954cf30b20a (.erase10 2 0 9 19 1 7 0x124ca248103 (.erase10 4 1 8 19 2 9 0x125954cf30b288 (.erase10 2 0 9 18 2 5 0x13252203 (.erase10 2 0 10 18 3 6 0x48a248103 (.failContra10 4 1 8 0x55b3cb4d220a)))))))))))))),
    (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 8 0x4944cf20d2c6 (.failContra10 2 1 6 0x58e1c5103)))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 0 7 0x134883cd2c6 (.failContra10 2 1 6 0x58e1c5103)))))
  ], by decide +kernel⟩

private theorem certsShard3_c1_g3_ok :
    ∃ ts, checkModelList modelsShard3_c1_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 7 0x1448f2c8346 (.failContra10 2 1 6 0x58e1c5103)))),
    (.triStar 4 1 (.triStar 3 1 (.triStar 3 0 (.triStar 6 1 (.triStar 6 2 (.triStar 7 1 (.triStar 5 0 (.failExc10 2 1 6 0x58b54c1c5 (.failContra10 2 2 7 0x1a6173513ce))))))))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 6 2 (.triStar 7 1 (.triStar 7 0 (.triStar 5 1 (.triStar 4 0 (.failExc10 2 1 6 0x59530b1c5 (.erase10 2 2 13 24 0 8 0x5d96903ce358 (.erase10 2 2 13 25 3 8 0x69865140f38d (.erase10 2 2 14 23 0 8 0x6995d140f38d (.erase10 2 2 14 26 1 8 0x65769140f38d (.erase10 2 2 16 24 1 7 0x195d840f38d (.failExc10 3 0 5 0x1a610382 (.failContra10 3 1 9 0x146d54ca44b245))))))))))))))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 8 0x49350f20d2c6 (.failContra10 2 1 6 0x5d63891c5)))))
  ], by decide +kernel⟩

private theorem certsShard3_c1_g4_ok :
    ∃ ts, checkModelList modelsShard3_c1_g4 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x125132cf346 (.failContra10 2 1 6 0x5895ce1c5)))))),
    (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 5 0x85133c6 (.failContra10 2 1 6 0x5d63891c5)))))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 6 2 (.triStar 3 0 (.triStar 5 1 (.triStar 2 2 (.triStar 6 1 (.triStar 4 0 (.triStar 7 2 (.triStar 6 0 (.triStar 7 0 (.triStar 2 1 (.failExc10 2 0 7 0x135512c8387 (.erase10 2 1 9 22 3 4 0x58d243 (.erase10 2 1 9 23 0 5 0x1758d24c (.erase10 2 1 13 23 3 6 0x5cd309183 (.triStar 23 0 (.erase10 2 2 10 25 0 6 0x6993ca404 (.erase10 2 2 15 25 3 4 0x64f284 (.triStar 25 0 (.failExc10 3 0 7 0x1650e210306 (.failContra10 3 2 6 0x60f3491c4)))))))))))))))))))))),
    (.triStar 2 0 (.triStar 6 2 (.failExc10 4 0 6 0x6d840d1c5 (.failContra10 4 2 6 0x55444e183))))
  ], by decide +kernel⟩

private theorem certsShard3_c1_g5_ok :
    ∃ ts, checkModelList modelsShard3_c1_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x513288103 (.failContra10 2 1 6 0x59530b1c5)))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x513288103 (.failContra10 2 1 6 0x59530b1c5)))),
    (.triStar 3 2 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 8 0x4944cf20d2c6 (.failContra10 2 1 6 0x5d63891c5))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 8 0x49351120e2c7 (.failContra10 2 1 7 0x195d634a246))))))
  ], by decide +kernel⟩

private theorem certsShard3_c1_g6_ok :
    ∃ ts, checkModelList modelsShard3_c1_g6 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.triStar 2 1 (.failExc10 3 0 7 0x1358f308445 (.failContra10 3 1 6 0x5501c6102)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c1` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c1_ok :
    ∃ ts, checkModelList modelsShard3_c1 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c1_g0_ok) certsShard3_c1_g1_ok) certsShard3_c1_g2_ok) certsShard3_c1_g3_ok) certsShard3_c1_g4_ok) certsShard3_c1_g5_ok) certsShard3_c1_g6_ok

private theorem certsShard3_c2_g0_ok :
    ∃ ts, checkModelList modelsShard3_c2_g0 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 7 1 (.failExc10 3 0 8 0x55650f211305 (.failContra10 3 1 6 0x4d01c6102)))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 2 1 (.failExc10 3 0 7 0x125cf211305 (.failContra10 3 1 6 0x5101c6102))))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 7 0x155122ca203 (.failContra10 2 1 6 0x58c1c6144)))),
    (.triStar 7 1 (.triStar 4 1 (.triStar 4 2 (.failExc10 2 0 7 0x134892ca203 (.failContra10 2 1 6 0x58c1c6144)))))
  ], by decide +kernel⟩

private theorem certsShard3_c2_g1_ok :
    ∃ ts, checkModelList modelsShard3_c2_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 7 1 (.triStar 4 1 (.triStar 4 2 (.failExc10 2 0 6 0x55320b283 (.failContra10 2 1 6 0x58c1c6144)))))),
    (.triStar 3 2 (.failExc10 2 0 6 0x5133cd184 (.failContra10 2 2 9 0x186da64c450283))),
    (.triStar 7 0 (.triStar 6 1 (.triStar 4 0 (.failExc10 2 1 6 0x595309183 (.failContra10 2 2 7 0x1a6583cb285))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x51220a243 (.failContra10 2 1 6 0x58c1c6144))))))
  ], by decide +kernel⟩

private theorem certsShard3_c2_g2_ok :
    ∃ ts, checkModelList modelsShard3_c2_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d5289203 (.failContra10 2 1 6 0x58c1c6144))))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x144d2289203 (.failContra10 2 1 6 0x58c1c6144)))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 1 6 0x5d53891c5 (.failContra10 2 2 8 0x65b611310283))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 7 0 (.failExc10 2 1 8 0x61654d30a246 (.failContra10 2 2 6 0x6993cb143)))))
  ], by decide +kernel⟩

private theorem certsShard3_c2_g3_ok :
    ∃ ts, checkModelList modelsShard3_c2_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 7 0 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 0 7 0x1348e214406 (.failContra10 2 1 5 0x17591283)))))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 7 0 (.triStar 4 0 (.triStar 3 1 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 5 0x13490386 (.failContra10 2 1 5 0x17591283)))))))))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 7 0x154d2210386 (.failContra10 2 1 6 0x5d644a103))))),
    (.triStar 3 2 (.failExc10 2 0 6 0x51344e1c4 (.failContra10 2 1 9 0x156165c934c286)))
  ], by decide +kernel⟩

private theorem certsShard3_c2_g4_ok :
    ∃ ts, checkModelList modelsShard3_c2_g4 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 6 2 (.triStar 7 0 (.failExc10 3 0 6 0x55240d1c5 (.failContra10 3 1 6 0x64b3cc244))))),
    (.triStar 6 2 (.triStar 7 0 (.failExc10 3 0 6 0x6d540d1c5 (.failContra10 3 1 7 0x185193cc2c4)))),
    (.triStar 7 1 (.triStar 3 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x49444f305 (.failContra10 2 1 6 0x58b5d0183)))))),
    (.triStar 3 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 7 0x144d244f305 (.failContra10 2 1 6 0x5d640b183)))))
  ], by decide +kernel⟩

private theorem certsShard3_c2_g5_ok :
    ∃ ts, checkModelList modelsShard3_c2_g5 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 7 0x1250c20f445 (.failContra10 2 1 6 0x5d640b183))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 7 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.triStar 6 1 (.triStar 7 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 1 12 21 0 7 0x1454c2ca1c6 (.erase10 2 2 13 24 1 7 0x1961140f38d (.erase10 2 2 13 24 3 8 0x5d961140f38d (.erase10 2 2 13 27 0 8 0x5d86d03d138d (.erase10 2 2 14 23 1 5 0x1b3d738d (.erase10 2 2 14 23 3 5 0x1b3d738d (.erase10 2 2 14 25 0 5 0x193585ce (.erase10 2 2 15 27 1 6 0x6d840f38d (.erase10 2 2 17 25 1 6 0x65741138d (.failExc10 4 0 7 0x1859438c282 (.erase10 4 1 8 21 0 7 0x1754d2c81c3 (.erase10 4 1 11 18 0 7 0x1748d2c81c3 (.failExc10 5 0 5 0x1b6513c2 (.failContra10 5 1 5 0x1548c2c8))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 3 1 (.triStar 4 2 (.triStar 7 1 (.triStar 4 0 (.triStar 2 0 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 23 1 10 0x6176da65140e34f (.erase10 2 2 13 24 1 8 0x6976513ce60d (.erase10 2 2 13 24 3 9 0x1769961140f38d (.erase10 2 2 13 25 3 8 0x3903da5d960d (.triStar 25 1 (.erase10 2 2 13 26 1 8 0x5d96913903cd (.erase10 2 2 13 26 3 8 0x5db68f44e60d (.erase10 2 2 14 23 1 4 0x68e5cd (.erase10 2 2 14 23 3 6 0x5da3d038d (.erase10 2 2 14 26 3 6 0x68f45038d (.erase10 2 2 15 23 3 5 0x1a3d738d (.erase10 2 2 15 24 0 5 0x185cf38d (.erase10 2 2 15 24 3 4 0x6173cd (.triStar 24 1 (.failExc10 3 0 5 0x153573c2 (.failContra10 3 1 7 0x164d2309206)))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 6 0 (.triStar 7 1 (.triStar 5 0 (.triStar 6 1 (.failExc10 2 0 6 0x4c9488144 (.failContra10 2 2 9 0x1961b5ce35140f)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c2_g6_ok :
    ∃ ts, checkModelList modelsShard3_c2_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 1 6 0x617309183 (.failContra10 2 2 6 0x6da450144)))),
    (.triStar 4 2 (.triStar 5 2 (.triStar 7 2 (.triStar 6 1 (.triStar 4 1 (.failExc10 2 0 9 0x125944c834b28f (.failContra10 2 1 6 0x658309183)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c2` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c2_ok :
    ∃ ts, checkModelList modelsShard3_c2 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c2_g0_ok) certsShard3_c2_g1_ok) certsShard3_c2_g2_ok) certsShard3_c2_g3_ok) certsShard3_c2_g4_ok) certsShard3_c2_g5_ok) certsShard3_c2_g6_ok

end ClassicalSchur.TriangleRamseyFour62
