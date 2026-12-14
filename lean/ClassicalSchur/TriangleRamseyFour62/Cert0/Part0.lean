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
# Mode-1 refutation certificates, shard 0, part 0 (chunks 0 to 4, 47 models, 955 `HTree` nodes)

Each theorem `certsShard0_cK_ok` checks the models of `modelsShard0_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard0_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard0_c0_g0_ok :
    ∃ ts, checkModelList modelsShard0_c0_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 10 0x55661750a24c2c8 (.erase10 2 1 8 21 2 9 0xa30b6165d5508 (.erase10 2 1 8 22 2 9 0x185d650a24c2c8 (.erase10 2 1 8 24 0 9 0x155942c9298308 (.erase10 2 1 9 20 2 9 0x1761650a30b248 (.erase10 2 1 9 21 0 9 0x1561650b28c248 (.erase10 2 1 9 22 2 7 0x1550c296248 (.erase10 2 1 9 23 3 7 0xc218517549 (.erase10 2 1 10 20 2 8 0x55758b24a508 (.erase10 2 1 10 22 2 8 0x5d858930b288 (.erase10 2 1 11 21 3 8 0x59550c2c9288 (.failExc10 3 0 5 0x1650a202 (.failContra10 3 1 7 0x175532c91c4))))))))))))))))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d21c6143 (.failContra10 2 1 9 0xb2885d6515318)))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 10 23 0 7 0x165d430b20a (.erase10 2 1 11 24 3 5 0xb297614 (.triStar 24 0 (.failExc10 3 0 7 0x1c58f298342 (.failContra10 3 1 8 0x51548e2c91c4)))))))))))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 9 0x1655750b289308 (.erase10 2 1 8 21 2 8 0x51754b289308 (.erase10 2 1 8 23 0 7 0x1854b297308 (.erase10 2 1 8 24 2 8 0x24b296518548 (.erase10 2 1 9 20 0 8 0x289217598554 (.erase10 2 1 9 21 2 6 0x54c2ca248 (.erase10 2 1 9 22 3 7 0x175952cc248 (.erase10 2 1 9 23 3 8 0x5955cb28c248 (.erase10 2 1 10 20 2 5 0x1758a254 (.erase10 2 1 10 24 2 8 0x317509615288 (.erase10 2 1 11 20 3 7 0x1755430b289 (.erase10 2 1 11 23 2 5 0x145cc2c9 (.erase10 2 1 11 23 3 6 0x5ca24830b (.triStar 23 0 (.failExc10 3 0 8 0x69c60f34a202 (.failContra10 3 1 8 0x5544ce2c91c4)))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c0_g1_ok :
    ∃ ts, checkModelList modelsShard0_c0_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 24 2 8 0x5d65492ca608 (.erase10 2 1 9 20 3 8 0x5d850b28c209 (.erase10 2 1 10 21 2 9 0x165d550b24830a (.failExc10 3 0 8 0x6d854f34a202 (.failContra10 3 1 6 0x4dc38b1c4))))))))))))))),
    (.triStar 2 1 (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 0 6 0x4d21c6103 (.erase10 2 1 8 21 3 10 0x5d66142ca309548 (.erase10 2 1 8 24 3 8 0x2c9217598554 (.erase10 2 1 9 20 3 10 0x5d62ca318548254 (.erase10 2 1 9 24 3 5 0x8518549 (.triStar 24 2 (.erase10 2 1 10 21 2 7 0x175152ca248 (.erase10 2 1 11 21 2 5 0x1454b248 (.erase10 2 1 12 21 3 6 0x54b288309 (.triStar 12 2 (.failExc10 3 0 7 0x1959434a202 (.failContra10 3 1 6 0x6952ce244))))))))))))))))))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6103 (.erase10 2 1 8 20 2 8 0x5575162ca248 (.erase10 2 1 9 20 2 8 0x6152ca588509 (.erase10 2 1 9 23 2 8 0x2ca556517248 (.erase10 2 1 9 23 3 6 0x296517248 (.erase10 2 1 10 20 2 7 0x165172ca248 (.failExc10 3 0 7 0x1b50f34a202 (.failContra10 3 1 7 0x125cb387244)))))))))))))))),
    (.triStar 2 1 (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 0 6 0x4d21c6103 (.erase10 2 1 8 20 2 8 0x6165172ca308 (.erase10 2 1 8 21 2 4 0x595508 (.erase10 2 1 9 20 0 7 0x155d42cc209 (.erase10 2 1 9 22 3 6 0x5d628c248 (.erase10 2 1 9 24 2 6 0x55460a209 (.erase10 2 1 9 24 3 6 0x617288309 (.triStar 24 0 (.erase10 2 1 10 20 0 8 0x6155cc2ca214 (.erase10 2 1 10 21 2 7 0x175152ca248 (.erase10 2 1 10 21 3 8 0x5d454b30a248 (.erase10 2 1 11 20 2 7 0x1650c2892c8 (.erase10 2 1 12 21 3 6 0x59530a248 (.triStar 12 2 (.failExc10 3 0 8 0x61a58a3cd202 (.failContra10 3 1 7 0x1355438b244)))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c0_g2_ok :
    ∃ ts, checkModelList modelsShard0_c0_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6103 (.erase10 2 1 9 21 2 7 0x165152ca209 (.erase10 2 1 9 21 3 9 0x1651854c2ca209 (.triStar 9 0 (.erase10 2 1 9 23 3 7 0xb2185d5509 (.erase10 2 1 10 22 2 8 0x5d458c2c8289 (.erase10 2 2 13 26 3 9 0x113ce6d975c35a (.erase10 2 2 13 27 0 9 0x1138f65d71b68d (.erase10 2 2 14 26 1 5 0x1b3ce35a (.erase10 2 2 14 28 1 5 0x1b3dc38d (.erase10 2 2 14 28 3 5 0x1b3dc38d (.triStar 28 0 (.erase10 2 2 15 28 1 5 0x1c68f38d (.failExc10 3 0 6 0x59c3cd282 (.failContra10 3 1 7 0x739551d484))))))))))))))))))))))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6103 (.erase10 2 1 11 22 2 9 0x1755428830b256 (.failExc10 3 0 7 0x1575828d202 (.failContra10 3 1 8 0x4dc58e2c91c4))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c0` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c0_ok :
    ∃ ts, checkModelList modelsShard0_c0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard0_c0_g0_ok) certsShard0_c0_g1_ok) certsShard0_c0_g2_ok

private theorem certsShard0_c1_g0_ok :
    ∃ ts, checkModelList modelsShard0_c1_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 6 0x4d21c6144 (.erase10 2 2 13 26 1 8 0x6dd6903d138d (.erase10 2 2 13 28 1 9 0x196da7113d038d (.erase10 2 2 13 29 0 9 0x1971a74f45038d (.erase10 2 2 13 29 1 9 0x1140e35b65c69d (.erase10 2 2 14 25 1 8 0x6da64e3d135d (.erase10 2 2 14 27 3 9 0x1971a6d13cd40e (.erase10 2 2 14 28 3 8 0x65d68f35070e (.triStar 14 1 (.erase10 2 2 15 26 3 8 0x65d34f41c68e (.erase10 2 2 16 26 3 7 0x1b6913cd40e (.triStar 26 1 (.failExc10 3 0 9 0x1b65650f34a202 (.failContra10 3 2 6 0x75c450144))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6144 (.erase10 2 1 8 21 2 7 0x9308594615 (.erase10 2 1 8 21 3 8 0x516615289308 (.triStar 8 0 (.erase10 2 1 9 20 2 5 0xa595254 (.erase10 2 1 9 20 3 5 0xa595254 (.triStar 20 0 (.erase10 2 2 13 25 1 9 0x1a6dc6503ce44d (.erase10 2 2 13 26 1 8 0x6dc6903ce44d (.erase10 2 2 13 26 3 9 0xf45075c6d935a (.triStar 13 0 (.erase10 2 2 14 25 1 5 0xf6da64e (.erase10 2 2 14 25 3 5 0xf6da64e (.triStar 25 0 (.failExc10 3 0 7 0x1650a219342 (.failContra10 3 1 8 0x49368b246387)))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6144 (.erase10 2 1 8 20 0 9 0x1561650c2ca248 (.erase10 2 1 8 21 2 5 0xc516548 (.erase10 2 1 8 21 3 5 0xc516548 (.triStar 8 0 (.erase10 2 1 10 24 2 8 0x5d65582c9288 (.erase10 2 1 12 20 2 9 0x1759550b28920c (.failExc10 3 0 7 0x1660f34a202 (.erase10 3 1 6 19 2 7 0x1d48e2d31c6 (.erase10 3 1 6 20 0 7 0xb1dd5124c6 (.erase10 3 1 6 20 2 9 0xb3877555124c6 (.erase10 3 1 6 21 2 7 0x155123891c6 (.erase10 3 1 6 29 0 8 0x51d4ce2c91c6 (.erase10 3 1 7 18 2 7 0xe51d1d3486 (.erase10 3 1 7 20 0 5 0x144d21c6 (.erase10 3 1 7 20 3 5 0x144d21c6 (.erase10 3 1 7 21 0 5 0x154d21c6 (.erase10 3 1 7 21 3 5 0x154d21c6 (.triStar 7 2 (.erase10 2 1 9 20 0 7 0x1550b30a248 (.failContra10 3 1 7 0x1250b24e1c6))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d21c6144 (.failContra10 2 1 9 0x9288316554617))))))
  ], by decide +kernel⟩

private theorem certsShard0_c1_g1_ok :
    ∃ ts, checkModelList modelsShard0_c1_g1 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6144 (.erase10 2 1 9 21 2 7 0x1651528c209 (.erase10 2 1 9 21 3 8 0x61454b28c248 (.triStar 21 0 (.erase10 2 1 10 24 2 9 0xb209297518595 (.failExc10 3 0 7 0x1560f34a202 (.failContra10 3 1 9 0x1671348b24718e)))))))))))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d21c6143 (.failContra10 2 1 9 0x1759460c2ca209)))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 21 3 9 0x1859454c28b248 (.erase10 2 1 8 22 3 9 0xa3095d8556508 (.erase10 2 1 8 23 2 9 0x1461758c28b248 (.erase10 2 1 9 20 2 7 0x1754a2d4248 (.erase10 2 1 10 24 0 9 0x155d460c2ca209 (.erase10 2 1 11 20 3 8 0x55850c2ca248 (.failExc10 3 0 5 0x1650b202 (.failContra10 3 1 9 0x1a5d530a352184))))))))))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 21 3 9 0x1751654c2ca248 (.erase10 2 1 8 23 2 7 0x1561730a248 (.erase10 2 1 8 23 3 9 0x145985cc2ca248 (.erase10 2 1 9 24 2 6 0x6172ca248 (.erase10 2 1 11 24 3 8 0x51858c28920b (.failExc10 3 0 5 0x1c2c8602 (.failContra10 3 1 9 0x1575448d28c184))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c1_g2_ok :
    ∃ ts, checkModelList modelsShard0_c1_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 3 9 0x185d650c2ca248 (.erase10 2 1 8 21 3 9 0x185d654c2ca248 (.erase10 2 1 8 23 2 4 0x215517 (.erase10 2 1 8 23 3 6 0x61730b248 (.erase10 2 1 10 20 2 7 0x15594309288 (.erase10 2 1 10 23 0 9 0x1454b318297248 (.erase10 2 1 11 20 0 8 0x5565d430a2c8 (.erase10 2 1 11 22 3 7 0x155d628b248 (.erase10 2 1 11 23 2 8 0x55430a5c920b (.erase10 2 1 11 23 3 5 0x1728b248 (.erase10 2 1 12 20 2 4 0x5cc50b (.failExc10 3 0 5 0x1a2c8582 (.failContra10 3 1 8 0x5154cd28c184)))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 7 0x1854a314248 (.erase10 2 1 8 20 3 6 0x61430b248 (.erase10 2 1 8 22 0 8 0x5d858c2ca248 (.erase10 2 1 8 22 3 8 0x61650c2ca248 (.triStar 8 2 (.erase10 2 1 8 23 2 5 0xc5d6508 (.erase10 2 1 8 23 3 5 0xc5d6508 (.triStar 8 0 (.erase10 2 1 9 21 2 6 0x296554248 (.erase10 2 1 9 21 3 7 0x175952ca248 (.triStar 21 0 (.erase10 2 1 9 22 3 5 0x14296248 (.triStar 9 2 (.erase10 2 1 11 21 3 5 0x1550b248 (.failExc10 3 0 5 0x1b2c8542 (.failContra10 3 1 7 0x1635718c284))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c1` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c1_ok :
    ∃ ts, checkModelList modelsShard0_c1 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard0_c1_g0_ok) certsShard0_c1_g1_ok) certsShard0_c1_g2_ok

private theorem certsShard0_c2_g0_ok :
    ∃ ts, checkModelList modelsShard0_c2_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 2 1 (.triStar 4 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 1 9 0x186995c738b243 (.erase10 2 0 6 18 2 10 0x59549350f28818d (.erase10 2 0 6 19 2 8 0x5944cf28818d (.erase10 2 0 6 21 3 9 0x1655350f28818d (.erase10 2 0 8 18 2 8 0x28d216553494 (.erase10 2 0 10 21 3 9 0x6288356495513 (.erase10 2 0 15 18 3 8 0x55250a20634f (.erase10 2 0 15 21 1 9 0x164d550a18f20d (.erase10 2 0 15 22 3 9 0x1259350a18f348 (.failExc10 3 2 9 0x1875564740f245 (.erase10 3 0 6 18 1 10 0x71749a4d138b188 (.erase10 2 0 6 20 2 8 0x4d250f28d206 (.erase10 2 0 6 22 3 5 0xf592546 (.erase10 2 0 8 20 1 6 0x51528f206 (.erase10 2 0 8 21 2 7 0x1254d28f206 (.erase10 2 0 8 22 1 7 0x1258f34a206 (.erase10 2 0 10 18 3 5 0x1548f286 (.erase10 2 0 10 19 1 6 0x5524ca206 (.erase10 2 0 10 22 2 6 0x59328d508 (.erase10 2 0 15 18 1 5 0x1448f206 (.erase10 3 0 6 19 1 9 0x1749a4d138b206 (.erase10 2 0 6 20 3 5 0xa513206 (.triStar 20 1 (.erase10 2 0 10 18 2 6 0x4d23ca206 (.erase10 2 0 10 20 3 6 0x50f34a206 (.erase10 3 0 6 23 2 7 0xb21c4974c6 (.erase10 3 0 6 28 2 8 0x49c5ce2112c6 (.erase10 3 0 8 18 1 8 0x38b5dc4d2206 (.erase10 2 0 8 22 2 4 0x592288 (.erase10 2 0 13 22 3 6 0x58f34a206 (.failContra10 3 1 5 0x1650d282))))))))))))))))))))))))))))))))))))),
    (.triStar 4 0 (.triStar 2 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 1 9 0x1961a5c738b243 (.erase10 2 0 6 20 2 9 0x154933ca21418d (.erase10 2 0 6 21 1 10 0x5924cf288546354 (.erase10 2 2 17 27 1 6 0x6dc450305 (.failExc10 3 2 7 0x74d925d685 (.erase10 3 0 8 22 2 9 0x62d16d7556218 (.erase10 2 0 6 19 3 10 0x4955933ca18d214 (.erase10 2 0 10 21 2 6 0x5133c654a (.erase10 3 0 14 27 2 6 0x59b44e218 (.failExc10 4 0 10 0x49b55938628c710 (.failContra10 4 2 9 0x1a4d750f1cd2c2)))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 5 1 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 1 7 0x1a5c91ce2c3 (.erase10 2 0 8 21 2 8 0x5565123ca348 (.failExc10 3 0 9 0x1138b21c615597 (.failContra10 3 2 9 0x1369b64f1d0245)))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 2 1 (.triStar 4 2 (.triStar 5 1 (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 1 7 0x196091ce2c3 (.erase10 2 0 6 18 1 7 0x1551228818d (.erase10 2 0 6 19 3 8 0x55348f28818d (.erase10 2 0 6 20 2 8 0x55250f28818d (.erase10 2 0 6 21 1 8 0x4d254f28d206 (.erase10 2 0 8 18 1 7 0x1550a192348 (.erase10 2 0 8 22 2 9 0x164d448f28620d (.erase10 2 0 10 22 2 9 0x1359548f18d288 (.erase10 2 0 13 22 1 8 0x20629359448d (.erase10 2 0 15 22 1 9 0x1355650a18f20d (.failExc10 3 2 9 0x1d65340f1da245 (.erase10 3 0 6 21 2 8 0x5d85512c818e (.erase10 2 0 6 18 3 7 0x1355228d206 (.erase10 2 0 6 22 2 8 0x3c82944d6486 (.erase10 2 0 8 19 2 7 0x1355228d206 (.erase10 2 0 10 19 3 7 0x1348f20d286 (.triStar 19 2 (.erase10 2 0 15 18 3 6 0x48a20f346 (.triStar 15 1 (.erase10 2 0 15 22 3 6 0x58848d18f (.triStar 15 2 (.erase10 3 0 6 22 3 8 0x6d660b388195 (.triStar 6 1 (.triStar 22 1 (.erase10 2 0 6 19 2 6 0x3564cf286 (.erase10 2 0 10 21 3 5 0x153d3286 (.triStar 10 1 (.erase10 3 0 6 23 2 7 0x1760b215386 (.erase10 3 0 6 24 3 6 0x6152c8386 (.erase10 3 0 6 27 1 6 0x44e5db546 (.erase10 3 0 6 27 3 7 0x166d1395206 (.erase10 3 0 8 23 3 7 0x175512ce206 (.erase10 3 0 8 27 3 6 0x5cb6d1206 (.triStar 8 2 (.erase10 3 0 11 22 3 5 0x1858b206 (.triStar 11 2 (.erase10 3 0 11 27 3 5 0x1745b2c6 (.triStar 27 1 (.failExc10 4 0 6 0x59038c286 (.failContra10 4 2 5 0x1348b1c2)))))))))))))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c2_g1_ok :
    ∃ ts, checkModelList modelsShard0_c2_g1 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 2 1 (.triStar 4 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 1 7 0x1a6491ce2c3 (.erase10 2 0 6 19 2 8 0x4954cf28818d (.erase10 2 0 6 21 1 6 0x4d53ca18d (.erase10 2 0 6 22 1 6 0x5933ca346 (.erase10 2 0 8 22 2 8 0x49654f286348 (.erase10 2 0 10 18 1 8 0x5954d23ca20d (.erase10 2 0 13 18 1 6 0x3565154d2 (.erase10 2 0 13 20 1 7 0x621655448d (.erase10 2 0 13 20 2 4 0x5544cd (.erase10 2 0 15 18 2 7 0x1354a3c848d (.erase10 2 0 15 22 1 7 0x1259518f28d (.failExc10 3 2 9 0x1a6d65c740f245 (.erase10 3 0 6 18 1 8 0x75949138b188 (.erase10 2 0 6 22 3 7 0x1258a3c818d (.triStar 22 2 (.erase10 2 0 15 20 3 7 0x1351218f20d (.erase10 3 0 6 18 3 9 0xb38819d614652 (.erase10 2 0 6 20 3 7 0x1448f288346 (.failContra10 3 0 8 0x65239444b188)))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 2 1 (.triStar 3 2 (.triStar 4 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.failExc10 2 1 9 0x195d868b1ce243 (.erase10 2 0 8 18 3 8 0x28f2165544d2 (.failExc10 3 2 7 0x771725a585 (.erase10 3 0 6 18 1 9 0x1975260b44e188 (.erase10 3 0 6 18 2 8 0x5126112ce188 (.erase10 2 0 10 18 3 8 0x51348f20d18a (.erase10 2 0 13 18 1 7 0x1548f28818d (.erase10 2 0 15 18 1 7 0x1548a20f18d (.erase10 2 0 15 21 2 7 0x1455228818f (.erase10 3 0 6 20 1 6 0x754488446 (.erase10 3 0 6 20 3 8 0x75250644e218 (.triStar 20 2 (.erase10 2 0 6 19 1 6 0x21448d4c6 (.erase10 2 0 6 19 3 6 0x3d448d4c6 (.triStar 19 2 (.erase10 2 0 10 20 3 5 0x13214286 (.erase10 3 0 6 24 1 7 0x146112ce206 (.erase10 3 0 6 25 3 9 0x1d4992d1388606 (.triStar 25 1 (.erase10 2 0 10 20 2 5 0x153ca506 (.erase10 3 0 6 29 3 4 0x758506 (.erase10 3 0 8 18 1 7 0x1275444e206 (.erase10 2 0 8 19 2 5 0x12353206 (.erase10 2 0 8 19 3 5 0x12353206 (.triStar 19 1 (.erase10 2 0 13 20 3 4 0x50d288 (.triStar 13 1 (.failContra10 3 0 4 0x50b206))))))))))))))))))))))))))))))))))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 10 0x5585d458930b20a (.erase10 2 1 8 21 2 9 0x1851654b24c288 (.erase10 2 1 8 23 2 9 0x930b616554217 (.erase10 2 1 8 24 0 9 0x1551760a24c2c8 (.erase10 2 1 9 20 2 8 0x2cc2565d8508 (.erase10 2 1 9 21 2 8 0x5d560a30b248 (.erase10 2 1 9 22 3 8 0x5d550b20a589 (.erase10 2 1 9 23 3 8 0x59550a20b5c9 (.erase10 2 1 10 21 3 7 0x851758a255 (.erase10 2 1 11 21 3 7 0x1654c20b289 (.failExc10 3 0 7 0x1951b3cd202 (.failContra10 3 1 5 0x1754b245)))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c2` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c2_ok :
    ∃ ts, checkModelList modelsShard0_c2 ts = true :=
  checkModelList_exists_append (certsShard0_c2_g0_ok) certsShard0_c2_g1_ok

private theorem certsShard0_c3_g0_ok :
    ∃ ts, checkModelList modelsShard0_c3_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 2 2 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 8 0x5d654928b214 (.erase10 2 1 8 21 2 8 0x3095d650a548 (.erase10 2 1 8 22 2 8 0x5d654928b214 (.erase10 2 1 11 21 2 6 0x59550b288 (.erase10 2 1 11 21 3 6 0x55424a20b (.triStar 11 0 (.erase10 2 2 13 29 1 9 0x1a65d6d140e3cd (.erase10 2 2 14 25 1 5 0x1d64f38d (.erase10 2 2 14 25 3 8 0x69d6d940f38d (.triStar 25 0 (.failExc10 3 0 7 0x1b5993cd202 (.failContra10 3 1 5 0x154ce185)))))))))))))))))))))),
    (.triStar 2 2 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.triStar 5 1 (.triStar 4 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 2 13 25 1 9 0x1b69c65140e3cd (.erase10 2 2 13 26 1 9 0x1d65c69140e3cd (.erase10 2 2 14 26 3 7 0xe35c6d975a (.erase10 2 2 15 26 3 8 0x6dc69140e34f (.failExc10 3 0 5 0x871a3c2 (.failContra10 3 1 8 0x55274938b185)))))))))))))))),
    (.triStar 2 1 (.triStar 2 2 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 4 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 8 0x5d65542c920a (.erase10 2 1 8 20 3 9 0x165545cb24c20a (.erase10 2 1 9 24 3 7 0x176162ca209 (.erase10 2 1 11 24 2 5 0x185092c8 (.erase10 2 1 11 24 3 7 0x176142892c8 (.triStar 24 0 (.erase10 2 2 13 25 0 7 0x1a71940f38d (.erase10 2 2 13 27 1 9 0x1d7196d140f38d (.erase10 2 2 14 26 0 9 0x1b65c69140f38d (.erase10 2 2 14 29 3 5 0xd69939d (.failExc10 3 0 7 0x1a60d2163c2 (.failContra10 3 1 7 0x137492c6385))))))))))))))))))))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 6 0x4d21c6143 (.failContra10 2 1 9 0x1559460a24830b))))))
  ], by decide +kernel⟩

private theorem certsShard0_c3_g1_ok :
    ∃ ts, checkModelList modelsShard0_c3_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 1 (.triStar 5 1 (.triStar 2 1 (.triStar 3 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 9 0x1d6dc6901d1304 (.erase10 2 0 6 18 2 10 0x4d25955083ca18d (.erase10 2 0 6 20 3 9 0xa18f353496554 (.erase10 2 0 10 18 2 9 0x1255650818f34a (.failExc10 3 2 9 0x1d6d56101cf245 (.erase10 3 0 6 23 2 8 0x4dc5ce20b191 (.erase10 3 0 6 25 3 8 0x44e1974d2719 (.erase10 3 0 11 18 2 9 0x127195c819138b (.erase10 3 0 14 18 3 8 0x71264b20644e (.failExc10 4 0 9 0x1d49a65028638c (.failContra10 4 1 9 0x136d87081d1243)))))))))))))))))),
    (.triStar 3 0 (.triStar 2 2 (.triStar 4 1 (.triStar 5 0 (.triStar 2 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 9 0x1d6da4501dc304 (.erase10 2 1 9 24 0 7 0x1760e2c9143 (.failExc10 3 2 7 0x74dd25a645 (.erase10 3 0 6 24 1 4 0x611386 (.erase10 3 0 6 24 2 6 0x60b211386 (.erase10 3 0 8 21 2 9 0xb44e21b597558 (.erase10 3 0 8 22 2 9 0xb44e21b557598 (.erase10 3 0 8 23 1 7 0x165d844e2c8 (.erase10 3 0 8 24 2 4 0x60e206 (.erase10 3 0 11 22 1 7 0x175984462c8 (.erase10 3 0 11 24 2 4 0x6112c6 (.erase10 2 1 9 23 2 5 0x182572c5 (.erase10 2 1 9 24 3 4 0x60b245 (.erase10 2 1 11 25 3 5 0x195cb243 (.triStar 25 2 (.erase10 2 1 14 23 3 6 0x5ce2c9143 (.triStar 23 2 (.erase10 3 0 6 21 3 9 0x1b5955d138b188 (.erase10 3 0 14 21 1 8 0x5955d118b20e (.erase10 3 0 14 22 3 5 0x85d558e (.erase10 3 0 14 27 3 6 0x2d66d5398 (.failExc10 4 0 7 0x1548c41b28e (.failContra10 4 1 7 0x1d1da218243)))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 2 1 (.triStar 3 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x76da31d704 (.erase10 2 0 6 18 1 4 0x48f346 (.erase10 2 0 6 18 2 6 0x48a20f346 (.erase10 2 0 8 18 2 4 0x48d206 (.erase10 2 0 8 20 1 7 0x1350a3cd212 (.erase10 2 0 8 21 2 9 0xa3cd593515212 (.erase10 2 0 8 22 2 4 0x595488 (.erase10 2 0 10 18 2 4 0x48f286 (.erase10 2 0 10 19 2 4 0x51348a (.erase10 2 0 13 22 1 8 0x4d650f20d292 (.erase10 2 0 15 19 1 7 0x1551334f20a (.failExc10 3 2 8 0x6994d01cf245 (.erase10 3 0 8 23 1 7 0x156d72d1388 (.erase10 3 0 8 23 2 7 0xe4566d5217 (.erase10 3 0 8 24 1 8 0x1915955cb608 (.erase10 3 0 14 27 3 5 0x1821b397 (.triStar 27 1 (.erase10 3 1 12 18 0 6 0x50d312284 (.erase10 3 1 12 18 3 4 0x48c284 (.triStar 18 2 (.erase10 3 1 13 20 3 6 0x50d30a102 (.erase10 2 0 6 22 3 7 0x1650828648d (.failExc10 4 0 9 0x63965dd29c314 (.failContra10 4 1 9 0x1a6556c7449203)))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 1 (.triStar 3 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 9 0x1a71b7501d1304 (.erase10 2 0 6 18 1 8 0x4d649528f18d (.erase10 2 0 6 19 2 6 0x4cf34a206 (.erase10 2 0 6 19 3 7 0x125933483c6 (.erase10 2 0 6 21 2 7 0x1354f288346 (.erase10 2 0 6 22 2 7 0x1358d2883c6 (.erase10 2 0 8 19 2 6 0x5563c8193 (.erase10 2 0 10 19 2 6 0x59534a193 (.erase10 2 0 13 19 3 5 0x133cd286 (.erase10 2 0 15 19 3 4 0x4cf348 (.triStar 15 2 (.failExc10 3 1 5 0x1b4cc282 (.failContra10 3 2 9 0x1a7165d01cf245))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c3_g2_ok :
    ∃ ts, checkModelList modelsShard0_c3_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 0 (.triStar 3 2 (.triStar 5 1 (.triStar 2 1 (.triStar 3 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 9 0x1c69d6d01d1304 (.erase10 2 0 6 18 1 9 0x628d3d6554493 (.erase10 2 0 6 20 1 9 0x1655350834a18f (.erase10 2 0 6 22 3 9 0x124d458a20d18f (.erase10 2 0 8 18 3 9 0x1549650d18a20f (.erase10 2 1 14 23 2 6 0x5d938b243 (.failExc10 3 0 8 0x512188751397 (.failContra10 3 2 9 0x1c6995901cf245)))))))))))))))),
    (.triStar 4 1 (.triStar 5 0 (.triStar 3 2 (.triStar 5 1 (.triStar 2 1 (.triStar 3 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x769d31c6c4 (.erase10 2 0 6 18 3 10 0x55459218a20d3d3 (.erase10 2 0 6 19 2 6 0x4ca20f346 (.erase10 2 0 6 22 1 5 0x123c6593 (.erase10 2 0 8 18 3 8 0x3483d5516493 (.erase10 2 0 8 20 1 8 0x55650d18f213 (.erase10 2 1 14 25 2 6 0x65738b243 (.failExc10 3 0 7 0x839d512658 (.failContra10 3 2 7 0x771625a5c5)))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c3` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c3_ok :
    ∃ ts, checkModelList modelsShard0_c3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard0_c3_g0_ok) certsShard0_c3_g1_ok) certsShard0_c3_g2_ok

private theorem certsShard0_c4_g0_ok :
    ∃ ts, checkModelList modelsShard0_c4_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.triStar 3 2 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 2 9 0x1759850c28920b (.erase10 2 1 8 21 0 9 0x1759550c2ca248 (.erase10 2 1 8 22 2 6 0x58c2ca248 (.erase10 2 1 8 23 3 8 0x6165cc2892c8 (.erase10 2 1 8 24 3 9 0x1751630a2582c8 (.erase10 2 1 10 21 3 7 0x185952ca248 (.erase10 2 1 10 23 0 8 0x61750c20b289 (.erase10 2 1 11 23 2 5 0x155cb288 (.erase10 2 1 11 23 3 6 0x5cc2482ca (.triStar 11 0 (.erase10 2 2 13 25 0 8 0x44d41d71b699 (.erase10 2 2 17 25 1 5 0x1939a351 (.erase10 2 2 17 25 3 5 0x1a650351 (.triStar 25 0 (.failExc10 3 0 8 0x6d664e40c282 (.failContra10 3 1 5 0x174d11c4))))))))))))))))))))))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 1 8 20 3 9 0x1655850c24b288 (.erase10 2 1 8 21 2 9 0x930b217594615 (.erase10 2 1 8 22 0 8 0x5d5594309288 (.erase10 2 1 8 23 2 5 0xc517588 (.erase10 2 1 9 20 3 8 0x5d558c20a254 (.erase10 2 1 9 22 3 7 0x82585d4556 (.erase10 2 1 10 22 3 8 0x61558c2ca209 (.failExc10 3 0 5 0xe594282 (.failContra10 3 1 8 0x5d54912091c4))))))))))))))))),
    (.triStar 2 2 (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 2 13 26 1 6 0x69140e3cd (.erase10 2 2 13 28 0 8 0x3d035d6dc65a (.erase10 2 2 14 25 0 7 0x1b71a350399 (.erase10 2 2 14 26 1 5 0x1a40d3ce (.erase10 2 2 17 27 1 7 0x1b69945038f (.erase10 2 2 17 27 3 6 0x6da40d44f (.triStar 27 0 (.failExc10 3 0 7 0x1a61030e282 (.failContra10 3 1 8 0x5544912481c4))))))))))))))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 1 (.triStar 5 1 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 2 0 6 0x4d21c6143 (.erase10 2 2 13 25 1 10 0x69d6d970e44f350 (.erase10 2 2 13 26 0 9 0xe4506dd71935a (.erase10 2 2 13 26 1 9 0x1d6d96903913cd (.erase10 2 2 14 25 0 9 0x1d71a64f45038d (.erase10 2 2 14 26 1 8 0x3db71069938d (.failExc10 3 0 7 0x1a61638c282 (.failContra10 3 1 7 0x154dd4491c4)))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c4_g1_ok :
    ∃ ts, checkModelList modelsShard0_c4_g1 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 3 0 8 0x6d855038c282 (.failContra10 3 1 7 0x164dc4491c4))))),
    (.triStar 2 0 (.triStar 4 0 (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x195da6091ce2c5 (.erase10 2 0 6 18 2 8 0x4d250d28f188 (.erase10 2 0 6 20 2 9 0x1649328d3c6508 (.erase10 2 0 6 21 3 8 0x4954cf34a206 (.erase10 2 0 8 18 2 7 0x1251334a188 (.erase10 2 0 8 21 1 4 0x553488 (.erase10 2 0 8 21 2 9 0x164d254f34a188 (.erase10 2 0 8 22 1 4 0x5944c8 (.erase10 2 0 8 22 2 4 0x595488 (.erase10 2 0 10 18 2 6 0x3554ca488 (.erase10 2 0 10 20 1 6 0x50d18f288 (.erase10 2 0 10 21 1 5 0x12195288 (.erase10 2 0 10 21 3 6 0x54f346288 (.triStar 21 2 (.erase10 2 0 15 19 1 6 0x4cd2863c8 (.erase10 2 2 16 27 1 6 0x6dc450303 (.failExc10 3 1 7 0x75d345c644 (.erase10 3 0 6 18 3 8 0x6d274e30a190 (.triStar 18 1 (.erase10 2 0 6 20 1 5 0x133c6512 (.erase10 2 0 10 19 3 5 0x144ca188 (.triStar 19 1 (.erase10 2 0 10 22 3 6 0x593346288 (.failContra10 3 0 4 0x69648a))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x195da6091ce2c5 (.erase10 2 0 6 18 1 10 0x5164954cd3ca188 (.erase10 2 0 6 18 2 10 0x5164954cd3ca188 (.erase10 2 0 6 19 1 8 0x51254d3c8193 (.erase10 2 0 6 20 3 9 0x125544cd28f206 (.erase10 2 0 6 21 1 7 0x144d534f206 (.erase10 2 0 6 22 2 7 0x154d634a206 (.erase10 2 0 6 22 3 9 0x1449358f34a206 (.erase10 2 0 8 18 1 7 0xf194553212 (.erase10 2 0 8 21 2 7 0xd1944954c8 (.erase10 2 0 10 18 2 5 0x1348a206 (.erase10 2 0 10 18 3 8 0x51348a18f548 (.failExc10 3 0 7 0x1a49640e286 (.failContra10 3 1 9 0x195d37091d1204)))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 1 9 0x195da6091ce2c5 (.erase10 2 0 6 18 1 8 0x55350d3c6212 (.erase10 2 0 6 18 2 8 0x55348f34a188 (.erase10 2 0 6 19 1 8 0x51348d28f188 (.erase10 2 0 6 20 2 5 0x14213486 (.erase10 2 0 10 18 2 5 0x13292206 (.erase10 2 0 10 18 3 6 0x51234f286 (.erase10 2 0 13 18 3 4 0x48d288 (.triStar 13 1 (.erase10 2 0 15 18 3 6 0x48f34a206 (.triStar 15 2 (.failExc10 3 0 5 0x1240e30a (.failContra10 3 1 9 0x1765c4c91d1204)))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c4_g2_ok :
    ∃ ts, checkModelList modelsShard0_c4_g2 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 2 1 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x185da6491ce2c5 (.erase10 2 0 6 19 3 8 0x5954cf34a206 (.failExc10 3 1 9 0x185d62091dd444 (.erase10 3 0 6 18 1 10 0x5526dc30640e299 (.erase10 3 0 6 18 3 9 0x126dc64e30a190 (.triStar 18 2 (.erase10 2 0 6 19 2 9 0x1549350d28f206 (.erase10 2 0 6 22 2 7 0x155933cd206 (.erase10 2 0 8 18 1 6 0x58d4c8486 (.erase10 2 0 8 18 2 7 0x154cf352206 (.erase10 2 0 8 21 1 4 0x546488 (.erase10 2 0 10 18 1 6 0x4cf48a206 (.erase10 2 0 10 18 3 4 0x48a206 (.erase10 2 0 13 21 3 6 0x5533cd188 (.triStar 13 1 (.failContra10 3 0 8 0x55949030e18a)))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 2 1 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 8 0x1ce65868b5c5 (.erase10 2 0 6 19 2 9 0x144964cd28f188 (.erase10 2 0 6 20 3 8 0x49650f34a206 (.erase10 2 0 6 21 2 9 0x1551258f34a206 (.erase10 2 0 8 19 2 6 0x3465164c8 (.erase10 2 0 8 21 1 7 0x1558d1933c8 (.erase10 2 0 10 21 2 8 0x516553346288 (.failExc10 3 0 9 0x1569d70e19030a (.failContra10 3 1 7 0x759845b644)))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c4` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c4_ok :
    ∃ ts, checkModelList modelsShard0_c4 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard0_c4_g0_ok) certsShard0_c4_g1_ok) certsShard0_c4_g2_ok

end ClassicalSchur.TriangleRamseyFour62
