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
# Mode-1 refutation certificates, shard 2, part 6 (chunks 11 to 13, 81 models, 585 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c11_g0_ok :
    ∃ ts, checkModelList modelsShard2_c11_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 1 7 0x1351230b209 (.failContra10 2 2 8 0x65868f39140d))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 7 0x1351228920c (.failContra10 2 2 8 0x6586913503ce))))))))),
    (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1655430b287)))),
    (.triStar 5 0 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 6 0x59430b287)))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g1_ok :
    ∃ ts, checkModelList modelsShard2_c11_g1 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 6 0 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 6 0x4d528c2c7)))))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x144d52ca247)))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 4 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1350c2ca247))))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 3 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1350930b287)))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g2_ok :
    ∃ ts, checkModelList modelsShard2_c11_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 8 0x4d550c24b287)))),
    (.triStar 5 0 (.triStar 6 0 (.triStar 3 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1354c2c9287))))),
    (.triStar 4 0 (.triStar 6 0 (.triStar 3 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1358930b287))))),
    (.triStar 5 0 (.triStar 3 1 (.triStar 2 2 (.triStar 5 1 (.triStar 7 1 (.triStar 2 0 (.triStar 4 2 (.triStar 6 2 (.triStar 4 1 (.failExc10 3 0 7 0x12698211387 (.failExc10 4 1 6 0x6974491c3 (.erase10 4 0 8 18 2 10 0x49b65855038c20a (.erase10 4 0 8 21 1 9 0x126d854c40e288 (.erase10 4 0 8 21 3 8 0x65260e30a215 (.triStar 8 2 (.erase10 3 1 10 19 3 5 0x154cd282 (.triStar 19 2 (.failContra10 4 0 8 0x61239030a548))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g3_ok :
    ∃ ts, checkModelList modelsShard2_c11_g3 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 3 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 0 5 0x1448d287 (.failContra10 2 1 5 0x1758e2c3))))))),
    (.triStar 7 2 (.triStar 3 1 (.triStar 4 2 (.triStar 6 2 (.triStar 6 1 (.triStar 5 2 (.failExc10 2 0 6 0x4883cd287 (.failContra10 2 1 5 0x1758e2c3)))))))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x164d530b247)))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1354a24c2c7))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g4_ok :
    ∃ ts, checkModelList modelsShard2_c11_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1354b289307)))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 8 0x4d654a24c2c7)))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x154cc24b287)))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 6 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 6 0x4d530b287)))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g5_ok :
    ∃ ts, checkModelList modelsShard2_c11_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x164d530b247)))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1354930b287)))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 6 0x5942cc247)))))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1551630b287))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g6_ok :
    ∃ ts, checkModelList modelsShard2_c11_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1458c28b247))))),
    (.triStar 4 0 (.triStar 6 0 (.triStar 6 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 6 0x4d530b287))))),
    (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1354930b287)))),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x144d530b247))))
  ], by decide +kernel⟩

private theorem certsShard2_c11_g7_ok :
    ∃ ts, checkModelList modelsShard2_c11_g7 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1350a30b247))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 3 1 (.triStar 7 1 (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.triStar 4 2 (.failExc10 2 1 6 0x61738b1c6 (.erase10 2 0 8 18 2 10 0x5924d550f28920d (.erase10 2 0 8 19 1 8 0x49454f349213 (.erase10 2 0 8 19 2 8 0x5944cf28920d (.erase10 2 0 8 20 2 8 0x49350f28d248 (.erase10 2 0 8 20 3 8 0x55350a3cd248 (.erase10 2 0 8 21 3 7 0xd495253508 (.erase10 2 0 8 22 2 6 0x2895564c8 (.erase10 2 0 8 22 3 7 0x1650f34a248 (.erase10 2 0 9 18 1 6 0x3d5512248 (.erase10 2 0 9 18 2 4 0x512248 (.erase10 2 0 9 22 2 5 0x164d2248 (.erase10 2 0 10 18 2 5 0x13292248 (.erase10 2 0 10 18 3 6 0x4943cd288 (.triStar 10 1 (.erase10 2 0 10 20 3 6 0x50f34a248 (.erase10 2 0 13 22 3 6 0x58f34a248 (.failExc10 3 0 8 0x6134912ce248 (.failContra10 3 1 5 0x1650d282))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 7 1 (.triStar 5 1 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d228834f (.failContra10 2 1 6 0x5cb60e1c6))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c11` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c11_ok :
    ∃ ts, checkModelList modelsShard2_c11 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c11_g0_ok) certsShard2_c11_g1_ok) certsShard2_c11_g2_ok) certsShard2_c11_g3_ok) certsShard2_c11_g4_ok) certsShard2_c11_g5_ok) certsShard2_c11_g6_ok) certsShard2_c11_g7_ok

private theorem certsShard2_c12_g0_ok :
    ∃ ts, checkModelList modelsShard2_c12_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 1 (.triStar 7 1 (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.triStar 4 2 (.failExc10 2 0 9 0x1455220f29324d (.failContra10 2 1 6 0x5cb60e1c6))))))))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 4 1 (.triStar 6 0 (.failExc10 3 0 6 0x5d434a182 (.failContra10 3 2 7 0x1a59240c205))))
  ], by decide +kernel⟩

private theorem certsShard2_c12_g1_ok :
    ∃ ts, checkModelList modelsShard2_c12_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 1 (.triStar 5 0 (.triStar 7 0 (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 2 8 0x65a5d140e34f))))))))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6))))
  ], by decide +kernel⟩

private theorem certsShard2_c12_g2_ok :
    ∃ ts, checkModelList modelsShard2_c12_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 6 0x59530a1c6))))))),
    (.triStar 4 2 (.triStar 4 0 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 7 0x1251320f346 (.failContra10 2 1 6 0x5d62c91c3)))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 3 1 (.triStar 7 1 (.failExc10 2 0 7 0x144c83cd286 (.failContra10 2 1 6 0x6172c91c3))))))
  ], by decide +kernel⟩

private theorem certsShard2_c12_g3_ok :
    ∃ ts, checkModelList modelsShard2_c12_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x1348f294346 (.failContra10 2 1 6 0x6172c91c3))))),
    (.triStar 4 1 (.triStar 4 0 (.failExc10 3 0 6 0x5d434a182 (.failContra10 3 1 6 0x61538b1c5)))),
    (.triStar 3 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 7 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 2 6 0x6da44f38d)))))))),
    (.triStar 3 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 7 0 (.failExc10 2 0 6 0x4c9488144 (.failContra10 2 1 5 0x1654b286)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c12_g4_ok :
    ∃ ts, checkModelList modelsShard2_c12_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 6 2 (.triStar 7 2 (.triStar 4 0 (.triStar 4 1 (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 5 0x13489203 (.failContra10 2 1 4 0x554287)))))))),
    (.triStar 4 0 (.triStar 4 1 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 6 0x59430a1c6))))
  ], by decide +kernel⟩

private theorem certsShard2_c12_g5_ok :
    ∃ ts, checkModelList modelsShard2_c12_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 3 0 (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251320f346 (.failContra10 2 1 6 0x5d638b1c5))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 6 0x4883cd286 (.failContra10 2 1 6 0x5ce58b1c5)))))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 3 0 (.triStar 6 0 (.triStar 5 0 (.triStar 6 1 (.triStar 2 1 (.triStar 7 1 (.triStar 2 0 (.triStar 7 0 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 24 3 9 0x1a65761140f38d (.erase10 2 2 13 25 1 8 0x3903da5d960d (.erase10 2 2 13 26 3 6 0x3da5ce60d (.erase10 2 2 14 23 3 8 0x6995d140f38d (.erase10 2 2 14 26 1 5 0x1a61738d (.erase10 2 2 15 23 1 5 0x1a5cf38d (.erase10 2 2 15 24 0 5 0x185cf38d (.erase10 2 2 15 24 1 5 0x185cf38d (.erase10 2 2 16 24 1 5 0x185d038d (.erase10 2 2 16 24 3 4 0x6103cd (.triStar 24 0 (.failExc10 3 0 5 0x195cf342 (.failContra10 3 2 7 0x164d140c244))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c12_g6_ok :
    ∃ ts, checkModelList modelsShard2_c12_g6 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 0 (.triStar 6 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 1 (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d2248103 (.failContra10 2 2 8 0x6985d138d40f)))))))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 5 0 (.triStar 6 1 (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 6 0x4884c9103 (.failContra10 2 2 7 0x186513d038d)))))))),
    (.triStar 3 1 (.triStar 5 2 (.triStar 7 2 (.triStar 3 0 (.triStar 6 0 (.triStar 7 1 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 6 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 1 10 20 2 7 0x1550c2ca1c6 (.erase10 2 1 12 22 2 7 0x1558c2ca1c6 (.erase10 2 2 13 25 3 8 0x6986513ce40d (.erase10 2 2 13 26 3 9 0x1b61769140f38d (.erase10 2 2 13 27 1 9 0x185da6d140f38d (.erase10 2 2 14 26 1 9 0x1961744f41a38d (.erase10 2 2 15 23 0 8 0x65844d6d73ce (.erase10 2 2 15 23 1 5 0x1a5cf38d (.erase10 2 2 15 24 1 8 0x6585d140e34f (.erase10 2 2 16 23 1 8 0x6585d140f38d (.erase10 2 2 16 24 3 7 0x1961740f38d (.failExc10 3 2 6 0x6da40f144 (.erase10 3 1 8 19 3 9 0x185924cc34a248 (.erase10 3 1 8 20 2 6 0x2944894c8 (.erase10 3 1 8 24 3 7 0x1461328d248 (.triStar 8 0 (.erase10 2 2 14 24 3 6 0x61140f38d (.triStar 14 0 (.failContra10 3 1 8 0x28d2544984c8)))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c12` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c12_ok :
    ∃ ts, checkModelList modelsShard2_c12 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c12_g0_ok) certsShard2_c12_g1_ok) certsShard2_c12_g2_ok) certsShard2_c12_g3_ok) certsShard2_c12_g4_ok) certsShard2_c12_g5_ok) certsShard2_c12_g6_ok

private theorem certsShard2_c13_g0_ok :
    ∃ ts, checkModelList modelsShard2_c13_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 6 0 (.triStar 7 1 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248144 (.failContra10 2 2 6 0x6d744f350))))))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 8 0x49550d20f286 (.failContra10 2 1 6 0x5d638b1c5))))),
    (.triStar 3 1 (.triStar 6 2 (.triStar 5 2 (.triStar 7 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 6 0x4883cd286 (.failContra10 2 1 5 0x1758e2c3)))))))),
    (.triStar 3 1 (.triStar 6 2 (.triStar 5 2 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d234a506 (.failContra10 2 1 5 0x1758e2c3)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c13_g1_ok :
    ∃ ts, checkModelList modelsShard2_c13_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 1 6 0x59430a1c6)))),
    (.triStar 5 2 (.triStar 6 2 (.triStar 7 1 (.triStar 4 1 (.triStar 6 1 (.triStar 2 2 (.triStar 5 1 (.failExc10 3 1 6 0x696449184 (.erase10 3 0 8 18 2 10 0x6585526ce30a210 (.erase10 3 0 8 21 1 8 0x6d849038a548 (.erase10 3 0 8 25 2 7 0xc395612219 (.erase10 3 0 10 18 1 8 0x60e5506d2288 (.erase10 3 0 12 18 2 6 0x49038a308 (.failExc10 4 0 7 0x195123cc207 (.failContra10 4 1 6 0x5d52ca143))))))))))))))),
    (.triStar 3 0 (.triStar 7 2 (.triStar 5 2 (.triStar 2 1 (.triStar 7 1 (.triStar 4 1 (.triStar 6 1 (.triStar 5 1 (.failExc10 2 0 7 0x124cd20a3c6 (.erase10 2 2 12 26 3 5 0x1b690303 (.triStar 26 1 (.failExc10 3 0 6 0x55640c28e (.failContra10 3 1 6 0x657449184)))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c13_g2_ok :
    ∃ ts, checkModelList modelsShard2_c13_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 7 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x14493211386 (.failContra10 2 1 5 0x16257343))))))),
    (.triStar 6 2 (.triStar 7 2 (.triStar 4 2 (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 6 0x44e5154c6 (.failContra10 2 1 6 0x29758c643)))))))),
    (.triStar 7 2 (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0x12513211386 (.failContra10 2 1 7 0x1961634c243)))))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x144d630a247))))
  ], by decide +kernel⟩

private theorem certsShard2_c13_g3_ok :
    ∃ ts, checkModelList modelsShard2_c13_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1655330b247)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x144d630a247)))),
    (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 9 0x1455358a30b247)),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x488185103 (.failContra10 2 1 7 0x1551330b247))))
  ], by decide +kernel⟩

private theorem certsShard2_c13_g4_ok :
    ∃ ts, checkModelList modelsShard2_c13_g4 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 2 1 (.triStar 4 1 (.triStar 4 2 (.triStar 7 1 (.triStar 5 2 (.triStar 6 2 (.failExc10 3 0 9 0x1669360844b24e (.failContra10 3 1 6 0x65434c102))))))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 1 (.triStar 7 1 (.triStar 6 1 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d2248143 (.failContra10 2 2 9 0x1b65761044f34e))))))))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 7 0 (.triStar 6 1 (.triStar 4 0 (.triStar 6 0 (.triStar 6 2 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2248103 (.erase10 2 2 13 24 3 7 0x1765844f38d (.erase10 2 2 13 25 1 8 0x40f39a5d960d (.erase10 2 2 13 27 0 7 0x176d13993cd (.erase10 2 2 14 23 3 5 0x1b5cf38d (.erase10 2 2 15 23 1 5 0x183d738d (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 7 0x154d42ca244))))))))))))))))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 6 1 (.triStar 4 0 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4c8489103 (.failContra10 2 2 9 0x185da65140d3ce))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c13_g5_ok :
    ∃ ts, checkModelList modelsShard2_c13_g5 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.triStar 6 0 (.triStar 4 0 (.triStar 5 1 (.triStar 5 2 (.triStar 6 1 (.triStar 7 0 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d2248144 (.erase10 2 2 13 24 0 8 0x6995d03ce358 (.erase10 2 2 13 25 1 7 0x1761944f38d (.erase10 2 2 13 27 0 7 0x176d93913cd (.erase10 2 2 14 23 0 8 0x40f69961738d (.erase10 2 2 14 25 3 5 0x1961738d (.triStar 25 0 (.erase10 2 2 14 27 1 5 0xf6d738d (.erase10 2 2 14 27 3 5 0xf6d738d (.triStar 27 0 (.erase10 2 2 15 23 1 5 0x183d738d (.failExc10 3 0 5 0x195cf342 (.failContra10 3 1 9 0x144d548a38b248))))))))))))))))))))))))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 6 0 (.triStar 6 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 6 0x4d2248143 (.erase10 2 2 13 23 0 9 0x186995cf45034e (.erase10 2 2 13 24 0 10 0x6986d94503ce357 (.erase10 2 2 13 25 1 7 0x1139a619357 (.erase10 2 2 13 25 3 7 0x1139a619357 (.erase10 2 2 13 27 1 6 0x45b60e5cd (.erase10 2 2 14 24 0 7 0x186513db38d (.erase10 2 2 14 25 1 5 0x1961738d (.erase10 2 2 15 23 0 6 0x6115cf38d (.erase10 2 2 16 23 1 6 0x5d140f38d (.erase10 2 2 17 23 1 4 0x5d140d (.failExc10 3 0 5 0x195d1382 (.failContra10 3 1 6 0x5123081c4))))))))))))))))))))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 2 0 6 0x5133cd1c6 (.failContra10 2 1 7 0x165d524b283))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c13` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c13_ok :
    ∃ ts, checkModelList modelsShard2_c13 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c13_g0_ok) certsShard2_c13_g1_ok) certsShard2_c13_g2_ok) certsShard2_c13_g3_ok) certsShard2_c13_g4_ok) certsShard2_c13_g5_ok

end ClassicalSchur.TriangleRamseyFour62
