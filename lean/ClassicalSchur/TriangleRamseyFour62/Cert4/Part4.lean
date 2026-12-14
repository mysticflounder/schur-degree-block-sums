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
# Mode-1 refutation certificates, shard 4, part 4 (chunks 10 to 14, 50 models, 790 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c10_g0_ok :
    ∃ ts, checkModelList modelsShard4_c10_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 5 2 (.triStar 4 1 (.failExc10 2 0 6 0x75a1c6143 (.erase10 2 1 8 18 2 9 0x196d748c24b20a (.erase10 2 1 8 19 0 10 0x65349b5cc24b288 (.erase10 2 1 8 23 3 10 0x65349b30a24b5c8 (.erase10 2 1 8 27 3 9 0x92ca6525d321b (.erase10 2 1 9 19 2 8 0x6d74cc2ca248 (.failExc10 3 0 7 0x1c6d8390282 (.failContra10 3 1 7 0x164d2449204))))))))))))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x1651a4c91ce2c5 (.erase10 2 0 6 27 2 9 0x1b5d274f34a206 (.failExc10 3 0 10 0x6d771518c40e29a (.failContra10 3 1 9 0x1651d6091d1204))))))))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x698206103 (.failContra10 2 1 9 0x1b5d348c2ca245))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 5 2 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 2 0 (.triStar 3 0 (.failExc10 2 1 6 0x3176d2285 (.failExc10 3 2 9 0x1551d5d140c1c4 (.erase10 3 1 6 18 0 9 0x1959a48e2c9206 (.erase10 3 1 6 18 2 9 0xe24b59a653192 (.erase10 3 1 6 19 2 7 0x194d2389206 (.erase10 3 1 6 22 0 7 0x1358e2c9206 (.erase10 3 1 6 22 2 6 0x19a6564d2 (.erase10 3 1 6 25 2 4 0x656486 (.erase10 2 0 7 26 1 7 0x196881c6103 (.erase10 3 1 6 26 2 4 0x6964c6 (.erase10 2 0 7 25 2 5 0x1a1d9184 (.erase10 2 0 8 25 3 6 0x6481c6103 (.triStar 25 2 (.failContra10 3 1 7 0x1349638b206)))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c10_g1_ok :
    ∃ ts, checkModelList modelsShard4_c10_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 7 0x1268c24b285 (.erase10 2 0 6 24 2 7 0x1d6081c6103 (.erase10 2 2 14 20 1 6 0x39955c594 (.erase10 2 2 15 21 3 9 0x197165503513ce (.erase10 2 2 15 28 0 8 0x6567103513ce (.erase10 2 2 16 20 1 9 0xd45055951c58e (.erase10 2 2 17 20 0 6 0x656510391 (.failExc10 3 1 9 0x164d228d31b184 (.erase10 3 2 7 20 0 9 0xf20955d5d8507 (.erase10 3 2 7 21 0 8 0x6175503c8247 (.erase10 3 2 7 21 1 9 0x1d6175503c9207 (.erase10 3 2 7 29 1 8 0x5157503c9207 (.erase10 2 0 6 24 1 6 0x7582061c3 (.erase10 2 0 8 24 3 4 0x608184 (.triStar 24 1 (.erase10 3 2 8 21 3 6 0x5503c9207 (.triStar 8 0 (.erase10 2 2 13 22 0 9 0x145595903d134e (.erase10 2 2 13 25 1 5 0x1665138d (.erase10 2 2 13 25 3 5 0x15399356 (.erase10 2 2 14 20 0 9 0x1551c6503d134e (.erase10 2 2 14 21 1 8 0x71551941134e (.erase10 2 2 14 25 1 7 0x1454f44d64e (.erase10 2 2 15 25 3 6 0x65044f38d (.erase10 2 2 15 28 1 6 0x3cd55c58e (.erase10 2 2 16 25 0 5 0x143d940e (.erase10 2 2 16 25 3 6 0x64f45038d (.erase10 3 0 11 25 3 6 0x65138b142 (.triStar 25 1 (.erase10 3 0 17 28 3 4 0x7112c5 (.erase10 2 2 13 28 3 5 0x1c41138d (.failExc10 4 0 7 0x1259030a382 (.failContra10 4 2 4 0x70f34b)))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 5 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x75a18f48d285 (.failContra10 2 1 7 0x85992db4c3))))),
    (.failExc10 5 0 9 0x126d55c940c183 (.failContra10 5 1 9 0x1959d70e20d1c2)),
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1a49d3cd285 (.failContra10 2 1 9 0x166d94c838b243))))
  ], by decide +kernel⟩

private theorem certsShard4_c10_g2_ok :
    ∃ ts, checkModelList modelsShard4_c10_g2 ts = true :=
  ⟨[
    (.failExc10 4 0 9 0x1951230f255442 (.failContra10 4 1 9 0x166176cb40a203)),
    (.triStar 2 1 (.triStar 3 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.failExc10 2 0 9 0x1b65748f18d285 (.erase10 2 1 7 19 0 8 0x7164ce2c9207 (.erase10 2 1 7 26 2 8 0x24b7166944c7 (.erase10 2 1 7 28 2 8 0x24b6967144c7 (.erase10 2 1 8 20 2 9 0x166932ce254207 (.erase10 2 1 8 26 0 5 0x81dc693 (.erase10 2 1 8 26 3 5 0x81dc693 (.triStar 8 2 (.erase10 2 1 9 19 0 6 0x4ce2c8247 (.erase10 2 1 9 22 2 8 0x6965132c9207 (.erase10 2 1 9 26 3 5 0x1a2ce248 (.erase10 2 1 9 28 3 7 0xb1da4dc589 (.erase10 2 1 11 20 0 6 0x51a24e2c8 (.erase10 2 1 14 28 3 5 0x1c508387 (.failExc10 3 2 9 0x1971348f34b202 (.erase10 3 0 6 21 2 8 0x6d754640a68e (.erase10 3 0 6 26 2 6 0x69030e286 (.erase10 3 0 6 26 3 7 0x1d40e5d519a (.triStar 6 1 (.erase10 3 0 12 26 3 5 0x1a40e306 (.triStar 12 2 (.erase10 2 1 8 20 0 6 0x51a3891c8 (.erase10 2 1 9 19 3 7 0x1350e2c9207 (.erase10 2 1 9 28 0 5 0x1c4ce1c9 (.triStar 28 2 (.failContra10 3 1 6 0x616509144))))))))))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 5 2 (.triStar 5 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x61d68b191385 (.failContra10 2 1 8 0x30a6d5487643))))))),
    (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 3 0 7 0x1971b30e282 (.failContra10 3 1 8 0x4956912481c5)))))
  ], by decide +kernel⟩

private theorem certsShard4_c10_g3_ok :
    ∃ ts, checkModelList modelsShard4_c10_g3 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x5db48d2863c5 (.failContra10 2 1 8 0x24b1da4dc584))))))),
    (.triStar 4 2 (.failExc10 2 1 6 0x653448143 (.failContra10 2 2 9 0x1c5d550f34b1c4))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1b489296305 (.erase10 2 2 13 19 0 6 0x5d33ce40d (.erase10 2 2 13 19 1 9 0x155dc4d13903cd (.erase10 2 2 13 20 1 7 0x103d7714353 (.erase10 2 2 13 20 3 9 0x1751c4d13903cd (.triStar 13 0 (.erase10 2 2 13 23 1 6 0x7173d04cd (.erase10 2 2 13 28 3 6 0x4145cf70d (.triStar 13 1 (.erase10 2 2 14 19 1 8 0x5d44cf45038d (.erase10 2 2 14 20 3 8 0x7144d140f38d (.erase10 2 2 14 21 0 6 0x3dc55338d (.erase10 2 2 14 23 3 4 0x5d44ce (.triStar 14 1 (.erase10 2 2 15 23 3 4 0x5cf38d (.failExc10 3 0 5 0x97173c2 (.failContra10 3 1 6 0x69538b205)))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 7 0x1948b289305 (.erase10 2 2 13 22 0 9 0x1c61654f391350 (.failExc10 3 0 8 0x6dc60b251382 (.failContra10 3 1 6 0x34c4d6484))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c10` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c10_ok :
    ∃ ts, checkModelList modelsShard4_c10 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c10_g0_ok) certsShard4_c10_g1_ok) certsShard4_c10_g2_ok) certsShard4_c10_g3_ok

private theorem certsShard4_c11_g0_ok :
    ∃ ts, checkModelList modelsShard4_c11_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 1 6 0x6532c8143 (.failContra10 2 2 9 0x1c5d551140c1c4))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.triStar 2 0 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x1265b58b28c245 (.erase10 2 2 13 21 0 10 0x5137155d140e34f (.erase10 2 2 14 21 3 9 0x1c4d55d140d3ce (.failExc10 3 0 7 0xd25c6576c2 (.failContra10 3 1 7 0x861a54e185))))))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.triStar 4 0 (.failExc10 2 1 9 0x136526cb28c245 (.erase10 2 2 13 21 3 9 0x165d551140e34f (.erase10 2 2 13 22 0 10 0x71755651140e34f (.erase10 2 2 13 23 1 5 0x165cf38d (.erase10 2 2 13 28 1 5 0xe55c58d (.erase10 2 2 14 20 0 7 0x1759444f34e (.erase10 2 2 14 20 1 7 0xe35c5d5516 (.erase10 2 2 14 21 1 8 0x59551140f34e (.erase10 2 2 14 23 1 7 0x155cd4543ce (.erase10 2 2 15 22 3 7 0x1559440e34f (.erase10 2 2 16 22 3 8 0x5d651140f34e (.erase10 2 2 17 23 1 7 0x155173513ce (.failExc10 3 0 8 0x65b5cb44e242 (.erase10 3 1 6 18 2 9 0x730d4d859a192 (.erase10 3 1 6 22 3 9 0x1369258a1cd306 (.triStar 6 0 (.erase10 2 2 13 20 0 6 0x54e58f354 (.erase10 2 2 13 20 1 5 0x163943cd (.erase10 2 2 13 23 3 6 0x5105d138d (.triStar 23 0 (.erase10 2 2 13 28 3 5 0x1c45438d (.triStar 28 0 (.erase10 2 2 14 21 3 6 0x59540f38d (.erase10 2 2 14 22 3 4 0x5953ce (.triStar 14 1 (.triStar 16 0 (.erase10 3 1 7 18 2 5 0x1648c1c6 (.erase10 3 1 7 22 3 5 0x121c658d (.triStar 22 2 (.erase10 2 0 6 24 2 6 0x61d207183 (.erase10 3 1 6 18 3 7 0x761368d192 (.erase10 3 1 6 19 3 7 0x731a613486 (.erase10 3 1 7 18 3 4 0x48c1c6 (.triStar 18 0 (.erase10 3 1 10 19 0 5 0x1348a1c6 (.erase10 3 1 10 19 3 4 0x4cd286 (.erase10 3 1 12 19 3 6 0x4cd30a1c6 (.triStar 12 0 (.failExc10 4 1 4 0x4cb287 (.failContra10 4 2 5 0x1b196383)))))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 2 2 (.triStar 3 1 (.triStar 5 1 (.triStar 5 2 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 2 1 (.failExc10 2 2 9 0x1c5584111d4304 (.erase10 2 0 6 18 2 10 0x65775a3ca246352 (.erase10 2 0 6 25 2 9 0x93c65da65d352 (.erase10 2 0 6 29 1 5 0x1919235d (.erase10 2 0 6 29 3 5 0x1919235d (.triStar 6 2 (.erase10 2 0 9 29 3 8 0x65a74a3cd246 (.erase10 2 0 10 25 1 8 0x5d974f24d286 (.erase10 2 0 10 29 2 7 0x1948f25d28d (.erase10 2 0 13 23 1 7 0x1774f24a18d (.erase10 2 0 13 23 2 5 0x965d5cd (.erase10 2 0 13 25 1 9 0x1a5d948a2463cd (.erase10 2 0 13 26 2 6 0x69d3ca18d (.erase10 2 1 8 19 2 6 0x4db38b205 (.failExc10 3 1 6 0x51d34c282 (.erase10 3 0 6 27 1 6 0x6d124e2c6 (.erase10 3 0 6 27 2 7 0x1764938b19b (.erase10 3 0 6 28 1 9 0x1365c44938b19b (.erase10 3 0 9 19 1 9 0x1c65344938b19b (.erase10 3 0 9 25 1 8 0x5d364938b19b (.erase10 2 0 6 23 2 7 0x1a6573c918d (.erase10 2 0 9 23 2 4 0x5cd246 (.erase10 3 0 9 27 1 6 0x6d138b246 (.erase10 3 0 9 28 2 6 0x1894dc5db (.erase10 3 0 11 19 2 7 0x1c6533862c9 (.erase10 2 1 14 19 3 6 0x4ce2c8143 (.triStar 14 2 (.erase10 3 0 11 23 1 5 0x95d36cb (.erase10 3 0 11 23 3 6 0x4c95c66cb (.triStar 23 2 (.erase10 3 0 17 19 3 6 0x5d344e18b (.erase10 3 0 17 23 1 5 0x134465cb (.failExc10 4 0 7 0xc51c197445 (.failContra10 4 1 8 0x5564d02872c8)))))))))))))))))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c11_g1_ok :
    ∃ ts, checkModelList modelsShard4_c11_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 2 (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x166d264b28c245 (.failExc10 3 0 9 0x1c6d960e290302 (.erase10 3 1 9 21 2 7 0x1a551247144 (.failExc10 4 1 9 0x166d85cb290203 (.failExc10 5 0 9 0x1c6d748e289204 (.erase10 5 1 6 24 2 7 0x146103c60c2 (.splitEdge 6 20 (.triStar 6 0 (.triStar 20 0 (.erase10 2 2 14 20 1 8 0x7185113503ce (.erase10 2 2 15 19 0 9 0xd4507185533d4 (.erase10 2 2 15 24 3 8 0x55460e35140f (.triStar 24 0 (.erase10 2 2 15 28 3 6 0x39c51060f (.erase10 3 2 6 22 3 6 0x59720f506 (.erase10 3 2 8 19 0 5 0x174cf188 (.erase10 3 2 8 20 0 8 0x5935cd3c6214 (.erase10 3 2 11 19 3 8 0x5d350d3cb206 (.erase10 3 2 11 22 0 8 0x4dd5882cf506 (.erase10 3 2 13 19 1 5 0x164c634b (.erase10 3 2 13 19 3 7 0x164cf20634b (.triStar 19 0 (.erase10 2 2 13 21 1 7 0x1c5503ce44d (.erase10 2 2 13 24 3 5 0x1340f60d (.erase10 2 2 13 28 1 7 0x1140d51c615 (.erase10 2 2 14 19 1 7 0x184d140f38d (.erase10 2 2 14 28 1 6 0x4dc40f38d (.erase10 2 2 15 28 1 5 0x133dc38d (.triStar 15 0 (.erase10 3 2 13 29 0 5 0x144cd19d (.failContra10 4 2 9 0x1d49a70e3491c6)))))))))))))))))))))))) .skip .skip (.erase10 3 2 8 20 0 4 0x50f206 (.erase10 3 2 11 29 0 8 0x59474d20f2c6 (.erase10 3 2 13 19 0 9 0x135dd50b3cd206 (.erase10 3 2 13 20 1 8 0x59374b20d506 (.erase10 2 2 14 20 0 8 0x55850d45038f (.erase10 5 1 6 24 3 4 0x614182 (.triStar 6 0 (.erase10 2 2 13 20 3 5 0x1839434f (.erase10 2 2 13 21 0 5 0x1854f354 (.erase10 2 2 14 19 3 6 0x38f5584d4 (.erase10 2 2 14 21 1 5 0xe353554 (.erase10 2 2 14 21 3 7 0x1551044f38d (.triStar 14 0 (.erase10 2 2 16 19 0 5 0x135103cd (.erase10 2 2 16 21 1 6 0x4cd55140e (.erase10 2 2 16 21 3 4 0x55140e (.triStar 16 0 (.failContra10 3 1 4 0x5491c4)))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 2 (.triStar 4 1 (.triStar 4 2 (.triStar 3 1 (.triStar 5 1 (.triStar 2 2 (.failExc10 2 1 7 0x136ce2c7205 (.erase10 2 0 6 18 3 9 0xa34919a616752 (.erase10 2 0 6 26 2 9 0xd24f19649d698 (.erase10 2 0 9 18 3 9 0x1675848d2863c9 (.erase10 2 0 10 18 2 8 0x75848d18f289 (.erase10 2 0 13 24 1 9 0x1a5926093ca18d (.failExc10 3 0 10 0x59c65a54e30a190 (.failContra10 3 2 8 0x4db60b3cd202)))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c11` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c11_ok :
    ∃ ts, checkModelList modelsShard4_c11 ts = true :=
  checkModelList_exists_append (certsShard4_c11_g0_ok) certsShard4_c11_g1_ok

private theorem certsShard4_c12_g0_ok :
    ∃ ts, checkModelList modelsShard4_c12_g0 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 2 1 (.triStar 4 1 (.triStar 5 1 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 1 7 0x164c735b303 (.erase10 2 0 6 18 1 8 0x69d48e2d1189 (.erase10 2 0 6 18 3 9 0x1869d48e2d1189 (.triStar 18 2 (.triStar 6 2 (.erase10 2 0 6 23 3 7 0xb25a617192 (.erase10 2 0 6 24 2 9 0x1a6172ce449486 (.erase10 2 0 6 26 1 6 0x69138b246 (.erase10 2 0 9 24 1 7 0xb4585d2246 (.erase10 2 0 9 24 3 6 0x2da612246 (.triStar 9 2 (.triStar 24 2 (.erase10 2 0 11 18 1 4 0x60b489 (.erase10 2 0 14 18 3 6 0x49138b246 (.triStar 18 1 (.erase10 2 0 14 23 2 5 0x1748e2c6 (.erase10 2 0 14 24 3 4 0x60e246 (.failExc10 3 0 7 0x1b60c28e197 (.failContra10 3 1 5 0x1d491242)))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 2 1 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x1b59264c24b285 (.erase10 2 2 13 19 1 9 0x154d85113903cd (.erase10 2 2 13 19 3 9 0xe40f35c5584d4 (.triStar 13 0 (.erase10 2 2 13 24 3 7 0x103dc513358 (.erase10 2 2 14 20 1 9 0x154d851140f38d (.erase10 2 2 14 24 3 8 0x4d461140f38d (.erase10 2 2 15 20 0 6 0x3cd55c518 (.erase10 2 2 16 19 1 7 0x184d139440f (.erase10 2 2 17 20 0 6 0x4d43913cd (.failExc10 3 0 8 0x24f6dc658342 (.erase10 3 2 7 19 0 8 0x5d44d1310207 (.erase10 3 2 7 19 1 8 0x51d5d344c207 (.failExc10 4 1 9 0x166d85cc24f203 (.failContra10 4 2 9 0x1c69349128718e)))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.triStar 4 0 (.failExc10 2 1 9 0x136526cc24b285 (.erase10 2 2 13 21 3 8 0x5d55113ce40d (.erase10 2 2 13 22 0 9 0x1139035c5d5594 (.erase10 2 2 13 28 3 9 0x155dc5113ce40d (.erase10 2 2 14 20 0 5 0xe357594 (.erase10 2 2 14 21 1 6 0x5d654f38d (.erase10 2 2 15 21 0 8 0x5d55113503ce (.erase10 2 2 15 22 3 7 0x1559440e34f (.erase10 2 2 15 28 3 5 0x1654f35c (.erase10 2 2 16 22 0 5 0x1739640d (.erase10 2 2 16 28 0 7 0x157113903cd (.erase10 2 2 17 20 0 8 0x59551140f38d (.erase10 2 2 17 22 3 6 0x5903ce44d (.failExc10 3 0 9 0x197176d138b242 (.erase10 3 1 6 18 2 7 0x719a4d6352 (.erase10 3 1 6 19 2 9 0xc287598693486 (.erase10 3 1 6 22 2 4 0x58d286 (.erase10 3 1 6 22 3 7 0x7313592346 (.triStar 6 0 (.erase10 2 2 13 20 1 5 0x1444f58d (.erase10 2 2 15 20 0 5 0x144503cd (.erase10 2 2 15 28 1 5 0x1c4143cd (.triStar 28 0 (.failContra10 3 2 6 0x75550f144))))))))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 1 6 0x6d338b144 (.erase10 2 2 7 20 1 10 0x7185564503081d4 (.erase10 2 2 7 21 0 9 0x18595511310207 (.erase10 2 2 7 24 0 8 0x4081dc616554 (.erase10 2 2 8 22 0 5 0x15590207 (.erase10 2 2 8 22 3 5 0x7556508 (.erase10 2 2 8 24 1 8 0x5166113101c8 (.erase10 2 2 12 21 0 7 0x10318554216 (.erase10 2 2 12 22 1 5 0x1840c216 (.erase10 2 2 12 24 0 7 0x1859140c207 (.erase10 2 2 16 20 0 5 0x18510207 (.erase10 2 2 16 20 3 8 0x556511307408 (.failExc10 3 1 5 0x1854c1c2 (.failContra10 3 2 5 0x16510204))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c12_g1_ok :
    ∃ ts, checkModelList modelsShard4_c12_g1 ts = true :=
  ⟨[
    (.failExc10 3 0 9 0x1c6576ce40c282 (.failContra10 3 1 9 0x1549825121a1c5)),
    (.failExc10 4 0 9 0x1859c6cd1902c5 (.failContra10 4 1 9 0x1d4d25c93cc202)),
    (.failExc10 5 0 9 0x1d61b5ce24a204 (.failContra10 5 1 9 0x165541cf19c403)),
    (.triStar 5 1 (.failExc10 2 0 6 0x698206103 (.failContra10 2 1 9 0x1b5d348c2ca245)))
  ], by decide +kernel⟩

private theorem certsShard4_c12_g2_ok :
    ∃ ts, checkModelList modelsShard4_c12_g2 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 2 9 0x1551c611210303 (.erase10 2 0 6 18 1 9 0x1d65728f352189 (.erase10 2 0 6 18 3 10 0x75a65728f349192 (.triStar 18 2 (.erase10 2 0 6 25 1 7 0x1948d28f246 (.erase10 2 0 6 25 3 7 0x1764a352246 (.triStar 25 2 (.erase10 2 0 6 29 3 6 0x29d649486 (.triStar 6 1 (.erase10 2 0 9 25 3 4 0x652246 (.erase10 2 0 9 26 1 7 0xa6993d2246 (.erase10 2 0 9 26 3 5 0xa699246 (.erase10 2 0 9 29 3 5 0x1d652246 (.triStar 9 2 (.failExc10 3 0 7 0x1469130f185 (.failContra10 3 1 8 0x55874840b284)))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 2 1 (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 0 (.triStar 2 2 (.failExc10 2 2 6 0x61540f103 (.erase10 2 0 6 18 3 9 0x1d5d944b392189 (.erase10 2 0 6 23 1 9 0x1d6525d138b246 (.erase10 2 0 6 29 3 7 0x1949d44b246 (.erase10 2 0 9 23 2 8 0x6525d138b189 (.erase10 2 0 9 29 1 6 0x2ce5dd489 (.erase10 2 0 9 29 3 8 0x5d275138b189 (.triStar 9 2 (.erase10 2 1 7 19 0 8 0x51a4cd20c1ca (.erase10 2 1 7 20 0 9 0xc69c58d2941d3 (.erase10 2 1 7 20 2 9 0x1a5944c834c287 (.erase10 2 1 7 22 2 7 0x835a513587 (.erase10 2 1 7 26 0 8 0x51a4cd20c287 (.erase10 2 1 7 26 2 7 0x1469334c287 (.erase10 2 1 8 19 3 8 0x6964cd30a207 (.triStar 19 0 (.erase10 2 1 8 26 0 4 0x693207 (.erase10 2 1 8 26 3 5 0xd693207 (.triStar 26 2 (.triStar 8 2 (.erase10 2 1 10 20 3 7 0x1c50d30a207 (.erase10 2 1 12 20 0 5 0x144cc207 (.erase10 2 1 12 20 3 6 0x50d30a207 (.triStar 20 2 (.failExc10 3 0 5 0x1a54f305 (.failContra10 3 1 7 0x1d5102c8284)))))))))))))))))))))))))))))))))))))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1d698589207183 (.failContra10 2 1 6 0x6d930a144))),
    (.triStar 5 2 (.triStar 4 2 (.triStar 5 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 8 0x18f35d6995c4 (.failContra10 2 1 8 0x4d66ce2c91c5)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c12_g3_ok :
    ∃ ts, checkModelList modelsShard4_c12_g3 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x1b5dd65118e2c4 (.erase10 2 1 8 19 2 9 0x124da58d28c207 (.failExc10 3 0 9 0x1b5da51118f305 (.failContra10 3 1 10 0x4d661521024b29d)))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c12` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c12_ok :
    ∃ ts, checkModelList modelsShard4_c12 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c12_g0_ok) certsShard4_c12_g1_ok) certsShard4_c12_g2_ok) certsShard4_c12_g3_ok

private theorem certsShard4_c13_g0_ok :
    ∃ ts, checkModelList modelsShard4_c13_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 7 0x1264a30b245 (.erase10 2 2 13 19 3 10 0x7154d440d3d160e (.erase10 2 2 13 20 1 9 0x1c5585103d134e (.erase10 2 2 13 24 1 4 0x61138d (.erase10 2 2 14 19 0 8 0x4d46103cd44e (.erase10 2 2 14 19 1 7 0x103556144ce (.erase10 2 2 14 21 1 7 0x1550f35844e (.erase10 2 2 15 19 0 8 0x5136103513ce (.erase10 2 2 15 21 3 8 0x4d85503513ce (.erase10 2 2 16 19 3 6 0x4d13cd40e (.failExc10 3 0 7 0x1960b44e242 (.erase10 3 1 6 21 3 4 0x695185 (.erase10 3 1 13 21 0 6 0x54634c144 (.erase10 2 2 15 19 1 5 0xf354553 (.erase10 2 2 16 20 1 7 0x145513d034e (.failContra10 3 2 9 0x1d5135c83ca407))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 9 0x136d748b289305 (.erase10 2 0 6 25 2 6 0x65d207183 (.erase10 2 2 13 24 1 10 0x55c59441138f358 (.erase10 2 2 15 21 0 10 0x71651541138d60f (.erase10 2 2 15 28 1 8 0x44e59550f718 (.erase10 2 2 16 24 0 9 0x1551c44e40d60f (.failExc10 3 2 9 0x1551d5d140c1c4 (.erase10 3 0 9 24 3 4 0x60d245 (.erase10 3 0 9 28 1 5 0x1c60d24f (.erase10 3 0 13 28 3 6 0x70f349142 (.triStar 28 1 (.erase10 2 2 16 20 0 8 0x45551071834f (.erase10 2 2 16 21 3 5 0x103d4615 (.triStar 21 0 (.erase10 3 1 6 18 0 9 0xb2884d6699486 (.erase10 3 1 6 19 0 9 0xb2885926994c6 (.erase10 3 1 8 18 0 6 0x4d264b206 (.erase10 3 1 8 19 2 5 0xa653488 (.erase10 3 1 8 19 3 5 0xa653488 (.erase10 3 1 10 22 2 6 0x65648b288 (.erase10 3 1 10 26 0 5 0x1368a206 (.erase10 3 1 14 22 0 7 0x1959a2ce286 (.erase10 2 2 13 20 1 8 0x5955113d038d (.erase10 2 2 13 22 3 8 0x51661140f38d (.erase10 2 2 16 20 1 8 0x5955113cd390 (.erase10 2 2 17 20 1 5 0x143cd450 (.failExc10 4 0 6 0x4545d2302 (.failContra10 4 1 6 0x74b4081c5)))))))))))))))))))))))))))))))))))))),
    (.triStar 5 2 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 8 0x49b58b30a245 (.erase10 2 0 7 26 2 7 0x186881c6103 (.erase10 2 2 13 21 0 10 0x5d551c4d140f38d (.failExc10 3 0 7 0x1971b2ce242 (.failContra10 3 1 6 0x55a347185))))))))))),
    (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x195db48918f345 (.failContra10 2 1 7 0xb71329a583))))
  ], by decide +kernel⟩

private theorem certsShard4_c13_g1_ok :
    ∃ ts, checkModelList modelsShard4_c13_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x75948d2463c5 (.failContra10 2 1 9 0x164db68a1ce2c4)))),
    (.triStar 2 0 (.triStar 4 1 (.triStar 4 0 (.triStar 3 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 4 2 (.failExc10 2 2 7 0x1c60f214284 (.erase10 2 0 6 18 1 6 0x752389446 (.erase10 2 0 6 18 2 9 0x1775948b251386 (.erase10 2 0 6 23 1 8 0x75748e2c9446 (.erase10 2 0 6 23 3 9 0x1b5d948b251386 (.erase10 2 0 6 25 3 7 0x939d5d2646 (.triStar 25 2 (.erase10 2 0 6 27 3 7 0xe25d6d7486 (.triStar 6 1 (.erase10 2 0 9 18 2 5 0x1948e246 (.erase10 2 0 9 23 1 6 0x3995d2246 (.erase10 2 0 9 25 2 4 0x652246 (.erase10 2 0 9 27 3 7 0x1b65138b246 (.triStar 27 2 (.erase10 2 0 14 23 3 5 0x1d397246 (.failExc10 3 0 8 0x713310397185 (.failContra10 3 1 7 0x1448844a242))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 4 1 (.triStar 5 2 (.triStar 2 2 (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x154cc3481c5 (.erase10 2 0 6 26 2 8 0x6964912c918e (.erase10 2 0 6 29 3 8 0x59d4912c918e (.erase10 2 0 9 26 2 7 0x639d61a252 (.erase10 2 0 9 29 3 9 0x1859d44b19224e (.erase10 2 0 11 22 1 7 0x1d59218b24e (.erase10 2 0 11 26 3 7 0x92da756392 (.failExc10 3 2 7 0x1348d3891c2 (.erase10 3 0 6 20 1 6 0x51128f306 (.erase10 3 0 6 22 3 9 0xa30669959c3d4 (.triStar 22 2 (.erase10 2 0 6 29 1 5 0x1d252386 (.triStar 29 2 (.erase10 3 0 6 20 3 5 0x1919c594 (.erase10 3 0 6 26 3 7 0x1a58a3143c6 (.triStar 6 1 (.triStar 26 2 (.erase10 2 0 17 22 3 6 0x59138b246 (.triStar 22 1 (.failContra10 3 0 5 0x14291306)))))))))))))))))))))))))))))),
    (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 9 0x1a59d61118e2c4 (.failContra10 2 1 8 0x6526cd3081c5))))
  ], by decide +kernel⟩

private theorem certsShard4_c13_g2_ok :
    ∃ ts, checkModelList modelsShard4_c13_g2 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 2 1 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 1 9 0x1651a4cc1cd205 (.erase10 2 0 6 18 1 8 0x6dd49138b286 (.erase10 2 0 6 18 2 8 0x2ce19d6d7652 (.erase10 2 0 6 23 3 9 0x1b5d94912ca386 (.erase10 2 0 6 25 3 8 0x2ca75748e646 (.triStar 25 2 (.erase10 2 0 10 18 1 6 0x49138b286 (.erase10 2 0 10 18 2 5 0x1948e286 (.erase10 2 0 10 23 1 6 0x3995d2286 (.erase10 2 0 10 25 3 5 0x12399286 (.erase10 2 0 10 29 3 5 0x1d652286 (.erase10 2 0 11 23 1 5 0x1748b286 (.erase10 2 0 11 23 3 4 0x5cb286 (.erase10 2 0 14 29 3 4 0x74e286 (.triStar 14 2 (.failExc10 3 0 7 0x1a5d034b184 (.failContra10 3 1 8 0x5153cc75824a))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 9 0x1d65728e192445 (.erase10 2 1 7 20 0 9 0x1369b50834c1cb (.erase10 2 1 7 20 2 9 0x1369b50834c1cb (.failExc10 3 1 8 0x55850c2891cf (.failContra10 3 2 9 0x136526ce2112c2)))))))))))),
    (.failExc10 4 0 9 0x195922ce254283 (.failContra10 4 1 9 0x1755a6071903c2)),
    (.triStar 2 2 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 7 0x1574a2503c4 (.erase10 2 0 6 25 2 7 0x1b651386143 (.erase10 2 1 7 18 3 9 0xd2c749a4dc317 (.erase10 2 1 8 18 3 9 0x1a49c5cd1cb20c (.failExc10 3 1 10 0x34828649b4d958e (.failContra10 3 2 7 0x1560f2d1245))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c13` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c13_ok :
    ∃ ts, checkModelList modelsShard4_c13 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard4_c13_g0_ok) certsShard4_c13_g1_ok) certsShard4_c13_g2_ok

/-- Every model of `modelsShard4_c14` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c14_ok :
    ∃ ts, checkModelList modelsShard4_c14 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 0 (.triStar 2 1 (.triStar 5 2 (.failExc10 3 0 8 0x6d858740c204 (.failContra10 3 1 7 0x1475734e282)))))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 8 0x7523066513c4 (.failContra10 2 1 9 0x1751a4ca2502c5)))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1d698589207183 (.failContra10 2 1 6 0x6d930b144)))
  ], by decide +kernel⟩

end ClassicalSchur.TriangleRamseyFour62
