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
# Mode-1 refutation certificates, shard 1, part 0 (chunks 0 to 2, 77 models, 588 `HTree` nodes)

Each theorem `certsShard1_cK_ok` checks the models of `modelsShard1_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard1_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard1_c0_g0_ok :
    ∃ ts, checkModelList modelsShard1_c0_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 0 (.triStar 5 0 (.triStar 6 0 (.triStar 2 1 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.triStar 3 2 (.triStar 5 1 (.triStar 6 2 (.failExc10 3 0 7 0x176081d12ce (.erase10 3 1 10 20 3 5 0x1448d282 (.triStar 20 2 (.erase10 3 2 9 19 3 6 0x6994c9185 (.triStar 9 1 (.failExc10 2 0 9 0x164d44873c828d (.erase10 2 1 9 23 3 6 0x5ce2c9183 (.triStar 23 2 (.erase10 2 1 11 24 3 4 0x60b246 (.triStar 11 2 (.erase10 2 1 11 25 2 5 0x195cb243 (.erase10 2 1 14 25 3 4 0x64e2c3 (.failExc10 4 0 4 0x65038a (.failContra10 4 1 6 0x611248143))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 2 1 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 7 0x144881cf28d (.erase10 2 1 9 23 0 7 0x185cb24e183 (.erase10 2 1 9 23 2 6 0x6172c9383 (.erase10 2 1 11 23 3 4 0x5cb246 (.triStar 23 2 (.erase10 2 1 11 25 2 7 0x193972c9183 (.erase10 2 1 14 25 0 6 0x657389183 (.erase10 2 1 14 25 3 4 0x64e2c3 (.triStar 14 2 (.erase10 2 2 12 26 3 6 0x71b68c144 (.triStar 12 1 (.erase10 2 2 16 26 0 6 0x69140c144 (.erase10 2 2 16 28 3 4 0x71a405 (.triStar 28 1 (.erase10 2 2 17 27 0 4 0x6da44c (.erase10 2 2 17 27 3 4 0x6d1305 (.triStar 27 1 (.failExc10 3 0 8 0x69560738b211 (.erase10 3 1 10 18 3 5 0x1448d282 (.triStar 10 2 (.erase10 3 1 10 27 2 5 0x1b35230a (.erase10 3 2 15 25 3 6 0x6503c9185 (.failExc10 5 0 5 0x1948c24f (.failContra10 5 1 6 0x6d02ca184))))))))))))))))))))))))))))))))))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 2 1 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.triStar 3 2 (.triStar 5 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 8 0x5954ca1cf20d (.erase10 2 1 9 25 3 6 0x64e2c9183 (.triStar 25 2 (.erase10 2 1 11 23 2 7 0x1760e2c9183 (.erase10 2 1 14 23 0 6 0x617389183 (.erase10 2 1 14 23 3 4 0x5ce2c3 (.triStar 14 2 (.erase10 2 2 12 26 3 6 0x71b68c144 (.triStar 26 1 (.erase10 2 2 16 27 1 5 0x1b690304 (.erase10 2 2 17 27 3 6 0x6d140c144 (.triStar 17 1 (.failExc10 4 0 5 0x1b61038a (.erase10 4 1 8 23 0 7 0x1c5d1248143 (.erase10 4 1 8 23 2 6 0x717448483 (.erase10 4 1 17 23 3 4 0x5d1203 (.erase10 4 2 13 25 3 5 0x1954d2c2 (.triStar 25 1 (.failExc10 5 0 7 0x146cf251317 (.failContra10 5 2 5 0x1348d202))))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 0 (.triStar 5 0 (.triStar 2 1 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.triStar 3 2 (.triStar 5 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 3 0 8 0x7185cb1d120e (.erase10 3 1 10 19 3 5 0x154cd282 (.triStar 19 2 (.erase10 3 1 12 21 3 6 0x54d30a102 (.triStar 21 2 (.erase10 3 2 15 25 3 5 0x1958f245 (.triStar 25 1 (.erase10 3 2 16 22 0 6 0x65058f185 (.erase10 3 2 16 22 3 4 0x590246 (.triStar 22 1 (.failExc10 4 0 8 0x4986cc1d038a (.failContra10 4 2 6 0x4cf34b182)))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard1_c0_g1_ok :
    ∃ ts, checkModelList modelsShard1_c0_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1759530b286))))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 6 0x5d530b286)))))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 8 0x59750a30b246)))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 9 0x1759550c2ca246)))
  ], by decide +kernel⟩

private theorem certsShard1_c0_g2_ok :
    ∃ ts, checkModelList modelsShard1_c0_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 0 (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 8 0x2cc2565d5506)))))),
    (.triStar 5 1 (.triStar 5 0 (.triStar 3 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 8 0x28c2565d5506)))))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0x165d52cc286))))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 6 0x317595286))))))
  ], by decide +kernel⟩

private theorem certsShard1_c0_g3_ok :
    ∃ ts, checkModelList modelsShard1_c0_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 5 0 (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 6 0x30a597506))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 9 0x145d558c2ca246))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 0 (.triStar 3 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1458c2892c6)))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 3 0 (.failExc10 2 0 6 0x4874c8143 (.failContra10 2 1 7 0x155cc24b286)))))
  ], by decide +kernel⟩

private theorem certsShard1_c0_g4_ok :
    ∃ ts, checkModelList modelsShard1_c0_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.triStar 3 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x155cc24b286))))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x4944cf287346 (.failContra10 2 1 9 0x1765858838b243)))),
    (.triStar 5 0 (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0xf4d2294346 (.failContra10 2 1 7 0x1758920e2c3)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard1_c0` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard1_c0_ok :
    ∃ ts, checkModelList modelsShard1_c0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard1_c0_g0_ok) certsShard1_c0_g1_ok) certsShard1_c0_g2_ok) certsShard1_c0_g3_ok) certsShard1_c0_g4_ok

private theorem certsShard1_c1_g0_ok :
    ∃ ts, checkModelList modelsShard1_c1_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 6 0x51334a486 (.failContra10 2 1 7 0x185c920e2c3)))))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x133d2294346 (.failContra10 2 1 7 0x1960920e2c3))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 8 0x51654c24b286))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 5 2 (.triStar 3 0 (.failExc10 2 0 6 0x4874c8143 (.failContra10 2 1 6 0x54950b286)))))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g1_ok :
    ∃ ts, checkModelList modelsShard1_c1_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 6 0x5d52cc286)))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 3 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x145c930b286)))))),
    (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 7 0x125131cf346 (.failContra10 2 2 9 0x1c69b650211304)))),
    (.triStar 3 1 (.triStar 5 1 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 0 8 0x4d25073cd286 (.failContra10 2 2 8 0x40871a64c6c4))))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g2_ok :
    ∃ ts, checkModelList modelsShard1_c1_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 6 0x4873cd286 (.failContra10 2 2 7 0x869931c6c4))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x155cc2892c6))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x155cc2c9286))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 8 0x51654c24b286)))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g3_ok :
    ∃ ts, checkModelList modelsShard1_c1_g3 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 7 0x125131cf346 (.failContra10 2 1 9 0x1865758938b205)))),
    (.triStar 4 0 (.triStar 5 2 (.triStar 6 2 (.triStar 6 0 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 8 0x55348a1cf346 (.failContra10 2 1 7 0x185d624b205)))))))),
    (.triStar 6 0 (.triStar 3 2 (.triStar 4 2 (.failExc10 2 0 9 0x155134873cd286 (.failContra10 2 1 8 0x65760e24b205))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 8 0x51758a24c2c6)))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g4_ok :
    ∃ ts, checkModelList modelsShard1_c1_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1458c2892c6))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1458b289306))))),
    (.triStar 5 1 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 7 0x1751630b246))))),
    (.triStar 5 1 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 7 0x1458a24c2c6)))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g5_ok :
    ∃ ts, checkModelList modelsShard1_c1_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 6 0x5d52cc246))))))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 9 0x165545cb28c246))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0xa317554586)))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0x9294595306)))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g6_ok :
    ∃ ts, checkModelList modelsShard1_c1_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4c8487144 (.failContra10 2 1 6 0x51528c246)))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1458a24c2c6))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1551630b246))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4c8487143 (.failContra10 2 1 7 0x1754b289306)))))
  ], by decide +kernel⟩

private theorem certsShard1_c1_g7_ok :
    ∃ ts, checkModelList modelsShard1_c1_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1754b289306))))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 1 (.triStar 6 2 (.triStar 3 1 (.triStar 5 2 (.triStar 6 1 (.triStar 2 1 (.triStar 4 1 (.failExc10 2 1 6 0x6172c8183 (.erase10 2 0 7 18 2 10 0x59349550a3c91cd (.erase10 2 0 7 19 2 8 0x5944cf2891cd (.erase10 2 0 7 20 2 9 0x1255350a3cd247 (.erase10 2 0 7 21 3 8 0x49350934f547 (.erase10 2 0 7 22 3 8 0x2894d648f547 (.erase10 2 0 9 18 2 7 0xd1d6513252 (.erase10 2 0 9 20 1 6 0x51528f247 (.erase10 2 0 9 21 2 5 0x143c7549 (.erase10 2 0 10 18 3 7 0x145523ca247 (.erase10 2 0 10 19 1 6 0x5524ca247 (.erase10 2 0 10 22 2 6 0x59328d509 (.erase10 2 0 13 18 2 5 0x15252347 (.failExc10 3 1 6 0x69434c102 (.erase10 3 0 7 19 1 9 0x126574d138b247 (.erase10 2 0 7 20 3 5 0xa513247 (.triStar 20 1 (.erase10 2 0 10 18 2 6 0x4d23ca247 (.erase10 3 0 7 23 2 6 0x2db4d21d7 (.erase10 3 0 7 27 2 8 0x49b5ce2512c7 (.erase10 3 0 9 18 1 8 0x38b5db4d2247 (.erase10 2 0 7 22 2 5 0x16252287 (.erase10 2 0 13 18 3 4 0x48d289 (.triStar 13 1 (.erase10 3 0 11 19 3 5 0x1348b247 (.erase10 3 0 17 19 3 6 0x4d138b247 (.failExc10 4 0 5 0x10592287 (.failContra10 4 1 6 0x4d1246143)))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard1_c1` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard1_c1_ok :
    ∃ ts, checkModelList modelsShard1_c1 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard1_c1_g0_ok) certsShard1_c1_g1_ok) certsShard1_c1_g2_ok) certsShard1_c1_g3_ok) certsShard1_c1_g4_ok) certsShard1_c1_g5_ok) certsShard1_c1_g6_ok) certsShard1_c1_g7_ok

private theorem certsShard1_c2_g0_ok :
    ∃ ts, checkModelList modelsShard1_c2_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 1 (.triStar 6 2 (.triStar 3 1 (.triStar 5 2 (.triStar 6 1 (.triStar 5 0 (.triStar 2 1 (.triStar 4 1 (.failExc10 2 1 6 0x6582c8183 (.erase10 2 0 7 18 1 7 0x155122891cd (.erase10 2 0 7 18 3 7 0x144d228f1cd (.triStar 18 2 (.erase10 2 0 7 19 3 7 0x1549328f247 (.triStar 19 2 (.erase10 2 0 7 20 3 5 0x142933c7 (.triStar 20 1 (.erase10 2 0 9 18 1 7 0x1348a3cd247 (.erase10 2 0 9 18 3 6 0x4ca48d247 (.triStar 9 2 (.erase10 2 0 9 22 2 5 0x16352247 (.erase10 2 0 9 22 3 4 0x592247 (.failExc10 3 0 9 0x1769654e2d11c9 (.failContra10 3 1 4 0x48c284))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 1 (.triStar 6 2 (.triStar 3 1 (.triStar 5 2 (.triStar 6 1 (.triStar 4 1 (.failExc10 2 1 6 0x6582c8183 (.erase10 2 0 7 18 2 9 0xa2473565154d2 (.erase10 2 0 7 19 2 8 0x5524cf2891cd (.erase10 2 0 7 21 1 6 0x4d53ca1cd (.erase10 2 0 7 21 3 5 0x121d3355 (.erase10 2 0 9 20 3 7 0x1449528d1c9 (.erase10 2 0 9 21 3 7 0x144d21cd255 (.erase10 2 0 9 22 2 7 0x134961cf349 (.erase10 2 0 10 20 3 7 0x144cf24734a (.erase10 2 0 10 21 2 7 0x134953ca24d (.erase10 2 0 13 18 1 5 0x1548a24d (.erase10 2 0 13 20 1 6 0x5123ca24d (.erase10 2 0 13 20 2 5 0x1428754d (.erase10 2 0 13 22 1 6 0x5162473cd (.failExc10 3 1 6 0x6d534c102 (.erase10 3 0 7 18 1 9 0x1751849138b1c9 (.erase10 2 0 7 22 3 6 0x5923c9347 (.triStar 22 2 (.failContra10 3 0 8 0x71849138b1c9))))))))))))))))))))))))))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 9 0x1751558c24b286))),
    (.triStar 3 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0x165d424a2c6)))))
  ], by decide +kernel⟩

private theorem certsShard1_c2_g1_ok :
    ∃ ts, checkModelList modelsShard1_c2_g1 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0x92d7554586)))))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4c8487144 (.failContra10 2 1 9 0x145d654c24b286))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1655730b286))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 0 6 0x4c8487143 (.failContra10 2 1 5 0x9515286))))))
  ], by decide +kernel⟩

private theorem certsShard1_c2_g2_ok :
    ∃ ts, checkModelList modelsShard1_c2_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x155cc2892c6)))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 6 0x51630b286)))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 7 0x1650c24b286))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 8 0x51654a24c2c6)))))
  ], by decide +kernel⟩

private theorem certsShard1_c2_g3_ok :
    ∃ ts, checkModelList modelsShard1_c2_g3 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 7 0x1454a24c2c6)))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 1 6 0x61738b185 (.failContra10 2 2 7 0x1c69940c204))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.triStar 6 0 (.failExc10 2 1 6 0x61738b185 (.failContra10 2 2 6 0x65c40c204)))))),
    (.triStar 3 0 (.triStar 5 1 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 1 6 0x61738b185 (.failContra10 2 2 8 0x40831c6da644))))))
  ], by decide +kernel⟩

private theorem certsShard1_c2_g4_ok :
    ∃ ts, checkModelList modelsShard1_c2_g4 ts = true :=
  ⟨[
    (.triStar 5 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 9 0x1759550c2ca246))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 8 0x2ca2555d6506)))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 8 0x5955ca30b246)))))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0x1458930b286)))))
  ], by decide +kernel⟩

private theorem certsShard1_c2_g5_ok :
    ∃ ts, checkModelList modelsShard1_c2_g5 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 7 0x1551630b246))))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 8 0x55750b30a246)))))),
    (.triStar 3 0 (.failExc10 2 1 6 0x61738b185 (.failContra10 2 2 9 0x1b65c691210304))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 6 1 (.triStar 6 2 (.triStar 4 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 7 0x134941cf28d (.failContra10 2 1 6 0x5cb60e185)))))))))
  ], by decide +kernel⟩

private theorem certsShard1_c2_g6_ok :
    ∃ ts, checkModelList modelsShard1_c2_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 1 (.triStar 6 1 (.triStar 5 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 9 0x135945473cd289 (.failContra10 2 1 6 0x60b5ce185)))))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 6 1 (.triStar 6 2 (.triStar 4 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 8 0x3c9354496553 (.failContra10 2 1 6 0x5cb60e185))))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 8 0x2ca3155d6506)))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 6 0x5d530b286))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard1_c2` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard1_c2_ok :
    ∃ ts, checkModelList modelsShard1_c2 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard1_c2_g0_ok) certsShard1_c2_g1_ok) certsShard1_c2_g2_ok) certsShard1_c2_g3_ok) certsShard1_c2_g4_ok) certsShard1_c2_g5_ok) certsShard1_c2_g6_ok

end ClassicalSchur.TriangleRamseyFour62
