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
# Mode-1 refutation certificates, shard 0, part 3 (chunks 15 to 20, 52 models, 1031 `HTree` nodes)

Each theorem `certsShard0_cK_ok` checks the models of `modelsShard0_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard0_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard0_c15_g0_ok :
    ∃ ts, checkModelList modelsShard0_c15_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 1 (.triStar 2 2 (.triStar 4 2 (.triStar 5 0 (.triStar 2 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 2 9 0x1d6da711310203 (.failExc10 3 1 7 0x1b4c745c205 (.erase10 3 0 6 18 3 10 0x59d65268c290386 (.erase10 2 0 10 18 1 9 0x154d448d24628f (.erase10 3 0 12 18 2 8 0x75a65229038c (.failExc10 4 0 9 0x1669754640d2c5 (.failContra10 4 1 6 0x71224c202))))))))))))))),
    (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 2 7 0x1d6da40c203 (.erase10 2 0 9 21 2 10 0x5944d228d18f255 (.failExc10 4 0 9 0x1449d60d1902c5 (.failContra10 4 1 8 0x69b54f309202))))))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 2 2 (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.triStar 2 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 2 9 0x1d69c4503086c3 (.failExc10 3 1 9 0x1675a5d12481c5 (.erase10 3 0 6 28 2 9 0x1549870c290386 (.erase10 3 0 10 18 2 8 0x49870c40e286 (.erase10 2 0 15 18 2 8 0x4d250d28918f (.erase10 3 0 10 21 1 9 0x1b55871038a18c (.erase10 3 0 10 28 1 7 0x1870c40e286 (.erase10 3 0 10 28 3 6 0x61c31038a (.triStar 10 2 (.triStar 28 2 (.erase10 2 0 9 21 3 9 0x164d250d18a255 (.erase10 2 0 13 18 2 7 0x1355224f34a (.erase10 2 0 13 19 1 7 0xd2954d43d2 (.failExc10 4 0 7 0x1370b40d185 (.failContra10 4 1 7 0x166cf24c202)))))))))))))))))))))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 2 2 (.triStar 4 1 (.triStar 4 2 (.triStar 5 0 (.triStar 2 1 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 2 6 0x6dc40c203 (.erase10 2 0 13 20 1 9 0x1651348a24634f (.failExc10 3 1 9 0x1955a1d125b205 (.erase10 3 0 6 28 2 8 0x59438a710306 (.erase10 3 0 10 28 2 6 0x70e40c286 (.erase10 3 0 12 20 3 8 0x5d439028670c (.erase10 3 0 12 22 3 8 0x5d639028670c (.erase10 3 0 12 23 1 4 0x316517 (.erase10 3 0 12 23 3 6 0x5dc40e28c (.triStar 23 2 (.failExc10 4 0 7 0x1448634b605 (.failContra10 4 1 7 0x154cc2483c2)))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c15_g1_ok :
    ∃ ts, checkModelList modelsShard0_c15_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 2 (.triStar 2 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.failExc10 3 2 9 0x1d5583cb1d9344 (.erase10 3 0 12 18 3 9 0x174d240e28668c (.erase10 3 0 12 19 3 8 0x71368e40a18c (.erase10 3 0 12 23 2 9 0x1349c5ce28640c (.erase10 3 1 9 27 2 7 0x146d1248142 (.failExc10 4 0 9 0x1549c64b190345 (.failContra10 4 1 8 0x6176cf1cc248))))))))))))))),
    (.triStar 2 0 (.triStar 4 1 (.triStar 3 0 (.triStar 3 2 (.triStar 2 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 1 9 0x1a6571ca34c603 (.erase10 2 2 15 29 0 7 0x1c7503c8144 (.failExc10 3 2 9 0x136996cf34b1c4 (.erase10 3 0 6 21 2 9 0x1855c5ce40a18c (.erase10 3 0 6 22 1 8 0x71758e310286 (.erase10 2 0 14 21 1 8 0x59254b25118e (.erase10 2 0 17 22 1 8 0x51648e2c9191 (.erase10 3 0 6 23 2 7 0x1c5ce310286 (.erase10 3 0 6 23 3 6 0x717310286 (.triStar 23 1 (.erase10 2 0 9 19 3 9 0x1455348e2d1189 (.erase10 2 0 9 20 2 8 0x5565122c9191 (.erase10 2 0 9 21 2 7 0x135952d1246 (.erase10 2 0 9 21 3 8 0x4d455138b189 (.triStar 21 1 (.triStar 9 1 (.erase10 3 0 6 24 3 4 0x617546 (.erase10 3 0 10 21 2 4 0x5d5286 (.erase10 3 0 10 22 1 8 0x6165d038c18a (.erase10 3 0 10 28 2 8 0x59570e31018a (.erase10 3 0 12 21 2 4 0x5cc546 (.erase10 3 0 14 23 1 6 0x5505ce286 (.erase10 3 0 16 24 3 7 0x185d038a18c (.failExc10 4 0 7 0x185502cd185 (.erase10 4 1 7 20 3 9 0x1a65474c3c9207 (.erase10 4 1 7 28 0 7 0x1a7143c8247 (.erase10 4 1 7 28 3 8 0x69970730f21d (.triStar 7 2 (.erase10 3 0 6 22 3 7 0x1559c40c286 (.triStar 22 2 (.triStar 24 1 (.failContra10 2 0 8 0x4d258e2c9191))))))))))))))))))))))))))))))))))))))))))),
    (.failExc10 5 0 9 0x144db60e24a204 (.failContra10 5 1 9 0x1749c1cf19d403)),
    (.triStar 2 0 (.triStar 3 2 (.triStar 2 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 1 9 0x186995cc1cd283 (.erase10 2 0 11 21 1 8 0x3892d6513495 (.erase10 2 0 17 22 2 9 0x125564ce2c9191 (.failExc10 3 2 7 0x1a58f1d7344 (.erase10 3 0 6 20 2 9 0xc40a19849d654 (.erase10 3 0 12 29 3 9 0x1265874e19030a (.erase10 3 0 14 20 3 8 0x75850640e28c (.erase10 2 0 9 20 3 8 0x59551138b189 (.erase10 2 0 9 21 2 9 0x62c9456512553 (.erase10 3 1 8 19 0 7 0x154d1248142 (.erase10 3 1 17 28 0 7 0x15711248142 (.failExc10 4 0 8 0x2d035651d5c5 (.erase10 4 1 7 28 2 9 0x1b55a70f309207 (.erase10 4 1 8 26 2 8 0x6dc68f3091c8 (.erase10 4 1 9 26 2 6 0x70c6891c8 (.erase10 4 1 9 28 3 5 0x1c1da248 (.triStar 28 2 (.erase10 2 0 6 18 1 8 0x59449138b246 (.erase10 2 0 9 19 3 8 0x49418b5514c9 (.triStar 9 2 (.failContra10 3 1 5 0x1c4d1202))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c15_g2_ok :
    ∃ ts, checkModelList modelsShard0_c15_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 6 0x512206103 (.failContra10 2 1 9 0x185d654c2ca245))),
    (.triStar 5 1 (.failExc10 2 0 6 0x513206103 (.failContra10 2 1 9 0x185d654c2ca245))),
    (.triStar 5 1 (.failExc10 2 0 6 0x513206103 (.failContra10 2 1 9 0x185d654c2ca245))),
    (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 0 10 0x4965532863cd509 (.failContra10 2 2 9 0x1b75c691210303))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c15_g3_ok :
    ∃ ts, checkModelList modelsShard0_c15_g3 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 2 9 0x1c69b751210303 (.erase10 2 0 6 18 2 8 0x51348f34a246 (.erase10 2 0 6 18 3 9 0x164d548f34a246 (.erase10 2 0 6 19 2 8 0x34f294593486 (.erase10 2 0 6 20 1 7 0x1448f34a246 (.erase10 2 0 6 21 1 6 0x4953cd246 (.erase10 2 0 6 21 3 7 0x1348a355246 (.erase10 2 0 9 18 3 5 0x14255486 (.erase10 2 0 9 19 1 5 0x133d2246 (.erase10 2 0 9 19 2 6 0x4cf34a246 (.erase10 2 0 9 22 1 5 0x163d2246 (.erase10 2 0 9 22 3 4 0x593489 (.triStar 9 2 (.failExc10 3 0 7 0x1645230f185 (.failContra10 3 1 7 0x1c6ca2102c4)))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c15` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c15_ok :
    ∃ ts, checkModelList modelsShard0_c15 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c15_g0_ok) certsShard0_c15_g1_ok) certsShard0_c15_g2_ok) certsShard0_c15_g3_ok

private theorem certsShard0_c16_g0_ok :
    ∃ ts, checkModelList modelsShard0_c16_g0 ts = true :=
  ⟨[
    (.failExc10 3 0 9 0x1c4951913db305 (.failContra10 3 1 9 0x1a61674840b284)),
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 5 1 (.triStar 2 2 (.triStar 3 2 (.triStar 4 1 (.failExc10 2 2 9 0x1d69c6d1210303 (.erase10 2 0 6 18 1 9 0x1551328f352189 (.erase10 2 0 6 18 3 10 0x59551328f349192 (.erase10 2 0 6 19 1 7 0x1348d28f246 (.erase10 2 0 6 19 3 7 0x144ca352246 (.triStar 19 2 (.erase10 2 0 9 19 3 4 0x4d2246 (.erase10 2 0 9 22 1 7 0xa5933d2246 (.erase10 2 0 9 22 3 5 0xa593246 (.triStar 9 2 (.erase10 2 0 10 18 1 5 0x13292246 (.erase10 2 0 10 18 3 4 0x48a246 (.triStar 18 2 (.erase10 2 0 10 19 3 4 0x4d2289 (.triStar 19 1 (.erase10 2 0 13 20 1 4 0x50d286 (.erase10 2 0 13 20 2 6 0x50f34a246 (.erase10 2 0 15 20 2 4 0x50f34a (.failExc10 3 0 5 0x1650f185 (.failContra10 3 1 8 0x69b54840b284))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 2 1 (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.failExc10 2 2 6 0x75c40f103 (.erase10 2 0 6 18 2 9 0x1651549138b246 (.erase10 2 0 6 19 3 9 0x165524d138b246 (.erase10 2 0 6 21 1 6 0x55138b246 (.erase10 2 0 6 22 3 8 0x3894554d6486 (.erase10 2 0 9 18 3 9 0x1651344e2d2246 (.erase10 2 0 9 19 2 8 0x5944d138b189 (.erase10 2 0 11 18 3 7 0x134913892c6 (.erase10 2 0 11 19 3 5 0x134892c6 (.erase10 2 0 17 18 1 5 0x13252446 (.erase10 2 1 7 23 0 8 0x65b60d2885c7 (.erase10 2 1 7 23 3 9 0x186976ca20c1cd (.erase10 2 1 8 24 0 6 0x5d834a207 (.erase10 2 1 8 24 3 7 0x1b5d834a207 (.triStar 24 2 (.failExc10 3 0 8 0x6dd4913cc185 (.failContra10 3 1 5 0x86932c4)))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 2 6 0x75c40f103 (.erase10 2 0 6 21 3 9 0x144d244b395246 (.erase10 2 0 11 19 2 8 0x4954d13862c9 (.erase10 2 1 7 23 2 9 0x1a6195cc20d287 (.erase10 2 1 8 23 3 5 0x195cd207 (.failExc10 3 0 9 0x166d270c1913c5 (.failContra10 3 1 8 0x6974d02882c4))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c16_g1_ok :
    ∃ ts, checkModelList modelsShard0_c16_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 0 (.failExc10 2 2 6 0x75c40f103 (.erase10 2 0 6 18 2 10 0x5544964d138b189 (.erase10 2 0 6 19 3 10 0x55449644b389193 (.erase10 2 0 6 21 1 9 0x1449355138b246 (.erase10 2 0 9 18 3 9 0x11396554193252 (.erase10 2 0 11 18 3 7 0x1349138b246 (.erase10 2 0 17 18 1 7 0x144d244b246 (.erase10 2 1 7 23 0 10 0x65a6176c830a1cd (.erase10 2 1 7 24 0 9 0x830a65a6d71d8 (.erase10 2 1 7 25 0 9 0x1a5db64a20d307 (.erase10 2 1 7 26 0 8 0x65a5d8348287 (.erase10 2 1 7 26 2 9 0x195d868d20c287 (.erase10 2 1 8 23 0 8 0x28c21b61a5c7 (.erase10 2 1 8 24 3 8 0x65a5d834a207 (.erase10 2 1 10 23 0 8 0x6985cd308287 (.erase10 2 1 10 25 3 5 0x75d960a (.failExc10 3 0 7 0x1a49544c185 (.failContra10 3 1 5 0x1960a204))))))))))))))))))))))))))),
    (.triStar 2 0 (.triStar 5 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 0 (.failExc10 2 2 6 0x75c40f103 (.erase10 2 0 6 18 1 9 0x164d449138b189 (.erase10 2 0 6 19 1 6 0x4d138b246 (.erase10 2 0 6 20 3 9 0x1649344b394246 (.erase10 2 0 6 21 2 9 0x1549351138b246 (.erase10 2 0 6 22 3 7 0x1351644b246 (.erase10 2 0 9 18 2 8 0x4d449138b189 (.erase10 2 0 9 22 1 6 0x2ce496509 (.erase10 2 0 9 22 3 8 0x49459138b189 (.triStar 9 2 (.erase10 2 0 11 20 3 5 0x123942c9 (.erase10 2 0 17 18 1 6 0x59244e2c9 (.erase10 2 0 17 19 1 6 0x4d41912c9 (.erase10 2 0 17 21 1 4 0x553491 (.failExc10 3 0 7 0x1a55244c185 (.failContra10 3 1 5 0x1958b284)))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 9 0xb44e595512253 (.failContra10 2 1 9 0x1a61764d20730a))))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 1 6 0x61630a144)))
  ], by decide +kernel⟩

private theorem certsShard0_c16_g2_ok :
    ∃ ts, checkModelList modelsShard0_c16_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 1 6 0x61630a144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x15513489207183 (.failContra10 2 1 6 0x61730a144))),
    (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 7 0x1354d2863c4 (.failContra10 2 1 8 0x59960e2c91c5))))))),
    (.triStar 3 1 (.triStar 4 2 (.triStar 5 1 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 7 0x154cd18f284 (.failContra10 2 1 8 0x6565ce2c91c5)))))))
  ], by decide +kernel⟩

private theorem certsShard0_c16_g3_ok :
    ∃ ts, checkModelList modelsShard0_c16_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 9 0x125535063cd284 (.failContra10 2 1 7 0x1859924e1c5)))),
    (.triStar 5 2 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 8 0x18f355513484 (.failContra10 2 1 9 0x1665824e2d71c5))))),
    (.triStar 3 1 (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 8 0x44b5524ce504 (.erase10 2 1 7 22 0 9 0xa34c657698587 (.erase10 2 1 8 22 2 9 0x1759a64d28c207 (.erase10 2 1 10 22 2 9 0x1759a60d20c287 (.failExc10 3 0 7 0x116953dd485 (.failContra10 3 1 9 0x164dc6cb210289)))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x125544d118e2c4 (.erase10 2 1 8 24 3 8 0x69660d30a1c8 (.failExc10 3 0 9 0x1a55231119b3c5 (.erase10 3 1 8 19 2 6 0x4d024b288 (.erase10 3 1 8 22 2 9 0x1c7564d02ca209 (.erase10 2 1 10 24 3 8 0x5985cd20c287 (.triStar 24 2 (.erase10 2 1 12 22 0 8 0x6965cd2881cc (.erase10 2 1 12 25 0 4 0x65758c (.erase10 3 1 8 19 3 7 0x1d4d02c920a (.triStar 19 0 (.erase10 2 1 8 23 0 7 0x1960d3081d7 (.erase10 2 1 10 23 2 6 0x59734a207 (.erase10 2 1 10 25 3 6 0x6585c830a (.failContra10 3 1 9 0x197162502ca213))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c16` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c16_ok :
    ∃ ts, checkModelList modelsShard0_c16 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c16_g0_ok) certsShard0_c16_g1_ok) certsShard0_c16_g2_ok) certsShard0_c16_g3_ok

/-- Every model of `modelsShard0_c17` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c17_ok :
    ∃ ts, checkModelList modelsShard0_c17 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x144954d118e2c4 (.erase10 2 1 7 23 0 8 0x69958d30a5c7 (.erase10 2 1 7 24 0 9 0xd28c6995d8587 (.erase10 2 1 8 23 2 7 0x165cd30a207 (.erase10 2 1 8 23 3 9 0x1a5995cd30a207 (.erase10 2 1 10 22 0 8 0x65758d308287 (.erase10 2 1 10 24 2 5 0x75985ca (.erase10 2 1 10 24 3 5 0x75985ca (.failExc10 3 0 9 0x1251971118f305 (.failContra10 3 1 7 0x1561724b288)))))))))))))))),
    (.triStar 2 1 (.triStar 3 1 (.triStar 2 0 (.triStar 4 2 (.triStar 5 1 (.triStar 3 0 (.triStar 5 2 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x125154d118e2c4 (.erase10 2 1 7 24 3 9 0x1761928835a1cc (.triStar 7 2 (.erase10 2 1 8 22 3 8 0x5d664d287308 (.erase10 2 1 10 22 0 7 0x1959820a1cc (.erase10 2 1 10 22 3 8 0x5cd58a64760c (.triStar 10 2 (.triStar 22 2 (.erase10 2 1 12 22 0 7 0x1858d20a1cc (.erase10 2 1 12 23 0 4 0x6995cc (.erase10 2 1 12 23 2 4 0x61758c (.erase10 2 2 9 29 0 6 0x75c40f243 (.failExc10 3 0 7 0xc3d4719485 (.erase10 3 1 8 21 2 7 0x1b61540b20a (.erase10 3 1 8 21 3 7 0x861529d25b (.triStar 21 0 (.erase10 2 1 10 23 3 6 0x65734828c (.failContra10 3 1 6 0x5d52c920a))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x144954d118e2c4 (.erase10 2 1 7 22 3 9 0x1a65858d288307 (.triStar 22 0 (.erase10 2 1 7 23 3 8 0x34c6586971d6 (.triStar 23 2 (.erase10 2 1 7 24 3 7 0x1961628d307 (.triStar 7 2 (.erase10 2 1 8 22 3 6 0x65634c207 (.erase10 2 1 8 23 3 7 0x1a5d834c207 (.triStar 23 0 (.erase10 2 1 10 22 3 6 0x61630a207 (.triStar 22 2 (.erase10 2 1 10 24 3 5 0x1834a207 (.erase10 2 1 13 24 3 4 0x60d30a (.triStar 13 0 (.failExc10 3 0 9 0x1449c65118f305 (.failContra10 3 1 5 0x182502ca)))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.failExc10 2 0 9 0x154d449118e2c4 (.erase10 2 1 7 23 0 8 0x34c1da6585d6 (.erase10 2 1 7 26 2 7 0xd31959a607 (.erase10 2 1 8 23 2 9 0x1761668d28c207 (.erase10 2 1 8 25 2 9 0x1859a64d28c207 (.erase10 2 1 10 23 2 8 0x599617348287 (.erase10 2 1 12 23 0 8 0x61768d288307 (.erase10 2 1 13 22 3 8 0x5d958a20734c (.triStar 22 0 (.erase10 2 1 13 24 3 5 0x173181cd (.triStar 24 0 (.failExc10 3 0 9 0x154d675118f305 (.failContra10 3 2 5 0x1948e342))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c18` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c18_ok :
    ∃ ts, checkModelList modelsShard0_c18 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.triStar 3 0 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 1 9 0x1661754a30b245 (.erase10 2 2 13 28 1 9 0x1971b69140f38d (.erase10 2 2 16 25 1 8 0x71b6993503ce (.failExc10 3 2 9 0x1c7584d044c1c4 (.erase10 3 1 6 22 2 9 0x125d650e28b206 (.erase10 3 1 10 18 2 8 0x59751218b288 (.failExc10 4 2 9 0x196d750d3cb203 (.failExc10 5 1 9 0x126da4c63ce1c2 (.splitEdge 6 19 .skip .skip (.triStar 19 2 (.erase10 2 0 6 20 2 7 0x144c81c6103 (.erase10 2 0 7 18 2 5 0x13487183 (.erase10 2 0 7 20 1 5 0x14487183 (.erase10 2 0 7 20 3 4 0x507184 (.triStar 7 2 (.erase10 2 0 8 18 3 6 0x4881c6103 (.erase10 3 1 6 22 0 7 0xb296512206 (.erase10 3 1 6 23 0 8 0x69748a38b206 (.erase10 3 1 6 23 2 4 0x5d4486 (.erase10 3 1 6 26 0 4 0x697506 (.erase10 3 1 8 22 0 7 0x1769628e206 (.erase10 3 1 8 26 3 5 0x1439a206 (.erase10 3 1 10 18 0 6 0x296512206 (.erase10 3 1 10 20 0 6 0x50e2ca206 (.erase10 3 1 10 20 3 6 0x58b50a206 (.triStar 20 2 (.erase10 3 1 10 26 3 6 0x68b38a206 (.erase10 3 1 11 18 0 7 0x143922ca206 (.erase10 3 1 11 18 3 4 0x48b288 (.erase10 3 1 11 26 2 4 0x6922c6 (.erase10 3 1 11 26 3 4 0x68b286 (.triStar 11 0 (.erase10 2 2 13 25 3 9 0x1d6d969044e34f (.erase10 2 2 13 26 0 8 0x75969044e3cd (.erase10 2 2 13 26 1 6 0x69140f38d (.erase10 2 2 14 25 1 4 0x69938d (.erase10 2 2 14 25 3 5 0x1a64f38d (.triStar 25 0 (.failContra10 3 1 4 0x50e288)))))))))))))))))))))))))))))) (.erase10 2 0 8 18 2 6 0x493207183 (.erase10 2 0 8 19 3 4 0x4c8183 (.erase10 3 1 11 18 2 9 0x1669448a18e2c8 (.erase10 3 1 14 20 0 8 0x5d648a18e508 (.erase10 3 1 14 22 3 8 0x28b39449a5d6 (.erase10 4 1 6 29 2 8 0x55374a4491c6 (.erase10 4 1 7 21 0 7 0x16553289187 (.erase10 4 1 10 21 3 8 0x59d54719124a (.splitEdge 6 18 .skip .skip (.triStar 18 2 (.erase10 3 1 6 23 2 7 0x1650e2972c6 (.erase10 3 1 6 26 3 6 0x6972c8486 (.erase10 3 1 8 22 2 6 0x696386214 (.erase10 3 1 8 26 0 7 0xa2da512188 (.erase10 3 1 10 20 2 8 0x5d250e2ca206 (.erase10 3 1 10 22 3 8 0x59250e2ca206 (.triStar 22 2 (.erase10 3 1 10 26 3 7 0x1a48b38a206 (.erase10 3 1 11 26 0 5 0x1268e2c6 (.erase10 3 1 14 18 3 7 0x1448b28e206 (.erase10 4 1 6 21 3 8 0x5925512891c6 (.erase10 4 1 9 18 3 7 0x164912891c6 (.erase10 4 1 9 22 3 7 0x125912891c6 (.erase10 4 1 9 29 0 6 0x747191289 (.erase10 4 1 17 18 2 7 0x154c94521c6 (.erase10 5 0 11 29 3 4 0x74b283 (.erase10 5 0 17 23 3 4 0x5d1284 (.splitEdge 6 21 (.triStar 21 0 (.erase10 3 1 6 26 2 5 0x1a2162c6 (.triStar 6 0 (.erase10 2 2 14 28 1 9 0x1035165d6dc39a (.erase10 2 2 15 28 1 9 0x1975a7103513ce (.erase10 2 2 17 25 3 8 0x34f45c69d6d9 (.erase10 3 1 8 22 3 6 0x58e2ca206 (.erase10 3 1 10 18 3 5 0x1648a206 (.triStar 18 0 (.triStar 10 2 (.erase10 4 1 6 29 3 5 0x1d252286 (.triStar 6 0 (.erase10 2 2 13 29 3 9 0x196da75044f38d (.erase10 2 2 16 26 1 8 0x65d68f350391 (.erase10 4 0 12 26 3 4 0x690305 (.triStar 12 1 (.erase10 2 2 13 25 3 8 0x71968f45034e (.erase10 2 2 13 26 0 6 0x68f45038d (.erase10 2 2 13 26 1 4 0x69138d (.erase10 2 2 13 28 3 6 0x3d971a38d (.triStar 28 0 (.triStar 13 1 (.triStar 11 2 (.failContra10 4 1 6 0x74744a246)))))))))))))))))))))))) .skip (.triStar 6 2 (.triStar 21 0 (.erase10 3 1 6 22 3 7 0x1648e2c8286 (.triStar 6 0 (.triStar 22 2 (.triStar 18 0 (.erase10 2 2 13 29 3 9 0x196da75044f38d (.erase10 2 2 16 26 1 9 0x1c65d68f35140e (.erase10 2 2 16 27 1 7 0x1d6ce35140f (.erase10 4 1 17 18 3 4 0x491247 (.triStar 18 0 (.erase10 2 2 14 28 1 8 0x71d6da3513ce (.erase10 2 2 15 28 1 8 0x7593503da39c (.erase10 2 2 17 25 3 8 0x71b69935140f (.erase10 4 0 14 24 3 4 0x718385 (.triStar 24 1 (.erase10 2 2 13 25 3 7 0x197503d138d (.triStar 25 1 (.erase10 2 2 13 26 1 7 0x1b69140f38d (.erase10 2 2 13 26 3 7 0x1d65a44f38d (.erase10 2 2 14 25 0 6 0x69940f38d (.erase10 2 2 14 25 1 5 0x1941a38d (.erase10 2 2 16 25 3 6 0x65140f38d (.triStar 16 0 (.triStar 25 1 (.triStar 23 2 (.failContra10 4 1 4 0x551246))))))))))))))))))))))))))) .skip))))))))))))))))))) (.erase10 2 0 6 20 3 5 0x14488183 (.triStar 20 2 (.erase10 2 0 7 18 3 6 0x4881c6103 (.triStar 7 2 (.erase10 2 0 8 19 1 5 0x13488183 (.triStar 19 2 (.erase10 3 1 6 22 0 8 0x59448e2ca206 (.erase10 3 1 6 23 0 6 0x29648b5c6 (.erase10 3 1 6 23 3 7 0x1751238b206 (.erase10 3 1 6 26 3 7 0x1a48b28e206 (.triStar 6 0 (.erase10 3 1 8 22 0 4 0x594206 (.erase10 3 1 8 22 3 6 0x58e2ca206 (.erase10 3 1 8 23 3 6 0x5ce2ca206 (.erase10 3 1 8 26 3 4 0x696206 (.triStar 8 0 (.erase10 2 2 14 27 3 6 0x69b44d3ce (.triStar 27 0 (.failContra10 3 1 5 0xe5d2206)))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 2 (.triStar 2 0 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 1 9 0x165d560b28c245 (.erase10 2 0 6 19 2 7 0x144c81c6103 (.erase10 2 0 7 19 3 4 0x4c7184 (.triStar 7 2 (.erase10 2 2 13 25 0 9 0x1d71969140e3cd (.erase10 2 2 13 25 1 9 0x1c6d969140f38d (.erase10 2 2 13 26 1 7 0xf39d6d935a (.erase10 2 2 13 27 1 7 0x196da44f38d (.erase10 2 2 13 29 1 7 0x1975139a3cd (.erase10 2 2 15 25 1 7 0x1a65140e3cd (.erase10 2 2 15 29 0 7 0x1d65a44e3cd (.erase10 2 2 15 29 3 5 0xd65d6cf (.triStar 29 1 (.failExc10 3 0 6 0x68960f142 (.failContra10 3 1 10 0x59549d28e2c8193))))))))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c19` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c19_ok :
    ∃ ts, checkModelList modelsShard0_c19 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 2 1 (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 7 0x1754b28c245 (.erase10 2 2 13 25 1 4 0x65138d (.erase10 2 2 13 27 3 9 0x1a75b6503d134e (.erase10 2 2 13 28 3 9 0x103d135d6da719 (.erase10 2 2 13 29 1 8 0x6dd6503d134e (.erase10 2 2 14 26 1 7 0x1a74f35944e (.erase10 2 2 14 27 1 7 0x1035d6da64e (.erase10 2 2 14 28 0 4 0x71a64e (.erase10 2 2 14 28 1 8 0x40d71a6d164e (.erase10 2 2 15 26 3 8 0x75a6503513ce (.erase10 2 2 15 28 0 8 0x75c6503513ce (.erase10 2 2 16 25 0 6 0x64f35140e (.erase10 2 2 16 28 3 6 0x7113cd40e (.erase10 2 2 17 26 3 7 0x103db69944e (.failExc10 3 0 7 0x1564b44e242 (.erase10 3 2 7 28 0 6 0x1dd61c4d2 (.erase10 3 2 8 29 3 8 0x71d4d23ca207 (.erase10 3 2 10 19 1 8 0x7184d03c81ca (.erase10 3 2 10 29 3 9 0x184937503c8287 (.erase10 3 2 15 19 0 7 0x1c48a2133c7 (.erase10 3 2 15 24 1 7 0x1d6102073ca (.erase10 3 2 16 18 0 8 0x61348840f287 (.erase10 3 2 16 29 1 7 0x1d4ca2103c7 (.erase10 2 2 13 26 0 7 0x1d6913d034e (.erase10 2 2 15 28 1 6 0x71a6513cd (.erase10 2 2 17 29 0 6 0x74f35140e (.erase10 3 1 6 22 0 6 0x59a34c184 (.erase10 3 2 8 19 1 8 0x75c48a20f1d3 (.erase10 2 0 6 18 1 6 0x4d22061c3 (.erase10 2 0 6 18 2 7 0x13488187103 (.erase10 2 0 6 19 3 6 0x4c81c6103 (.erase10 2 0 8 18 3 4 0x488184 (.triStar 18 1 (.triStar 8 0 (.triStar 8 1 (.erase10 2 2 13 25 3 5 0x1d45938d (.erase10 2 2 15 25 3 5 0x194113cd (.triStar 25 0 (.erase10 3 1 12 20 3 4 0x50d305 (.erase10 3 1 12 22 0 5 0x1650d306 (.erase10 3 1 13 22 3 6 0x58d306144 (.erase10 3 2 7 24 3 7 0x184d02883c7 (.erase10 3 2 7 28 3 6 0x2927133c7 (.triStar 7 1 (.erase10 3 2 8 24 0 5 0x1c2983c8 (.erase10 3 2 8 24 3 6 0x6103ca207 (.erase10 3 2 10 18 3 4 0x612288 (.triStar 10 0 (.erase10 3 2 16 24 1 5 0x18490207 (.erase10 3 2 16 24 3 4 0x610288 (.triStar 16 0 (.failExc10 4 1 5 0x182521c3 (.failContra10 4 2 6 0x5932cf346))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x1855758a24c2c5 (.erase10 2 2 13 27 0 8 0x69940f6ce351 (.erase10 2 2 13 27 1 4 0x6d138d (.erase10 2 2 14 26 1 8 0x65c68f44d6ce (.erase10 2 2 14 29 0 8 0x65d40f6d134e (.erase10 2 2 15 25 3 8 0x7196d044f34e (.erase10 2 2 15 26 0 6 0x65a3d139b (.erase10 2 2 15 27 0 4 0x6d13cd (.erase10 2 2 15 28 3 6 0x7106cd3ce (.triStar 28 0 (.erase10 2 2 16 26 1 7 0x1a6d140f38d (.erase10 2 2 16 26 3 7 0x1a6d140f38d (.triStar 26 0 (.erase10 2 2 16 29 3 7 0x1d69c34f390 (.erase10 2 2 17 28 1 8 0x65a70d4503ce (.failExc10 3 0 7 0x156cb251382 (.erase10 3 2 10 19 1 6 0x4d020f287 (.erase10 3 2 10 28 0 6 0x50870f287 (.erase10 3 2 10 28 3 6 0x5133ca707 (.triStar 10 1 (.erase10 2 2 13 25 0 6 0x35968e710 (.erase10 2 2 13 25 1 7 0x1971140f34e (.erase10 2 2 13 26 3 7 0x196913ce40d (.triStar 26 0 (.erase10 2 2 13 29 1 5 0x1d64f38d (.erase10 2 2 13 29 3 7 0x1d65140f38d (.triStar 29 0 (.erase10 2 2 14 29 1 7 0x1d65140f38d (.erase10 2 2 15 25 1 6 0x65140f38d (.erase10 2 2 15 26 1 7 0x1945a40f38d (.erase10 2 2 15 29 3 4 0x75a3cd (.erase10 2 2 16 25 3 5 0x194503cd (.erase10 2 2 16 29 0 5 0x1d6503ce (.triStar 29 1 (.erase10 3 2 8 19 1 5 0x132903c8 (.erase10 2 0 6 19 3 6 0x4c81c6103 (.failExc10 4 1 7 0x1551124a1c3 (.failContra10 4 2 7 0x164cd3cb206))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 3 0 (.triStar 5 2 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 7 0x1759530b245 (.erase10 2 2 13 25 0 9 0x1a71b40f44e359 (.erase10 2 2 13 27 1 9 0xf44d39d71a65b (.erase10 2 2 13 29 3 9 0xf44e35c69d6d9 (.erase10 2 2 14 26 0 9 0x1c75a65140f34e (.erase10 2 2 14 28 1 8 0x75c6d940d44e (.erase10 2 2 15 26 3 8 0x75b6993513ce (.erase10 2 2 15 29 0 9 0x1c75b6503513ce (.erase10 2 2 16 25 1 8 0x69b64f35140e (.failExc10 3 0 7 0x1955b44e242 (.erase10 3 2 7 28 1 9 0x1375c5102883c7 (.erase10 3 2 7 29 0 8 0x20a1dc4dd614 (.erase10 3 2 8 19 1 9 0x1c4d475028f207 (.erase10 3 2 8 24 3 9 0x1351d6103ca207 (.erase10 3 2 8 28 3 8 0x4dc61440a1c8 (.erase10 3 2 10 19 3 8 0x51d4d03ca207 (.erase10 3 2 10 28 0 5 0x84dc60a (.erase10 3 2 10 28 3 5 0x84dc60a (.triStar 10 1 (.failExc10 4 0 5 0x1c650382 (.failContra10 4 1 7 0x1b51844a1c3)))))))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 2 1 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x1855758a30b245 (.erase10 2 0 7 19 3 4 0x5131c4 (.erase10 2 2 14 29 1 7 0x1975a44f34e (.erase10 2 2 16 27 1 10 0x7196dd6913cd40e (.failExc10 3 0 9 0x1c61a5912ce242 (.erase10 3 1 6 29 3 4 0x753185 (.erase10 3 1 13 29 0 6 0x74634c144 (.erase10 2 2 13 28 3 7 0x193d171d38d (.erase10 2 2 16 25 0 8 0x71a6513cd40e (.erase10 3 2 7 23 0 8 0x6574903c8287 (.erase10 3 2 7 23 3 9 0x1b65740f212287 (.triStar 23 1 (.erase10 2 0 6 18 2 5 0x13487183 (.erase10 2 0 6 18 3 6 0x4d21c6103 (.triStar 18 1 (.erase10 2 0 8 20 3 6 0x5081c6103 (.erase10 3 2 7 25 3 7 0xa657214487 (.triStar 7 0 (.erase10 2 2 16 25 1 4 0x65140f (.failContra10 3 2 6 0x64840f287))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c20_g0_ok :
    ∃ ts, checkModelList modelsShard0_c20_g0 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 2 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 7 0x1560a30b245 (.erase10 2 2 13 25 3 10 0x69d65b40d3d170e (.erase10 2 2 13 26 3 8 0x6da7103d134e (.erase10 2 2 13 28 1 4 0x71138d (.erase10 2 2 14 25 0 4 0x71b64e (.erase10 2 2 14 25 1 9 0x1d65b40f35c44e (.erase10 2 2 14 26 1 4 0x6da64e (.erase10 2 2 14 29 1 5 0xd75a64e (.erase10 2 2 15 26 0 8 0x6dc6903513ce (.erase10 2 2 15 29 3 7 0x1a75c4113ce (.erase10 2 2 16 26 3 6 0x6913cd40e (.erase10 2 2 16 28 0 6 0x70f35140e (.failExc10 3 0 7 0x1670b251382 (.erase10 3 1 6 29 3 4 0x753185 (.erase10 3 1 13 29 0 6 0x74634c144 (.erase10 2 2 15 25 3 5 0xf35a759 (.erase10 2 2 16 25 0 5 0x1a64d40f (.erase10 2 2 16 29 3 6 0x7513d038d (.triStar 29 1 (.erase10 3 2 7 23 0 8 0x6574903ca207 (.erase10 3 2 8 18 3 8 0x5d44903ca207 (.triStar 18 1 (.erase10 3 2 8 23 0 6 0x5d03ca207 (.erase10 3 2 8 25 1 7 0xf657294207 (.erase10 3 2 8 25 3 7 0x10652294207 (.triStar 8 0 (.erase10 2 2 13 26 1 4 0x69938d (.triStar 26 0 (.erase10 2 2 13 28 3 5 0x1c41a44d (.triStar 28 0 (.failContra10 3 1 5 0x154cd184)))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 7 0x1660b28c245 (.erase10 2 2 13 27 1 9 0x1c75a6d03d134e (.erase10 2 2 16 26 1 9 0x1d71b68f45034e (.failExc10 3 0 9 0x1661d6cb44e242 (.erase10 3 2 7 25 1 9 0xf20a6954994c7 (.erase10 3 2 8 21 3 9 0x1255368f290207 (.erase10 3 2 10 25 3 9 0x1565368f210287 (.erase10 3 2 15 18 1 8 0x6554902881cf (.erase10 3 2 15 25 0 9 0x1549968a2103c7 (.failExc10 4 1 9 0x1655374a2511c3 (.failContra10 4 2 10 0x65b4943c834b5c6))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 5 2 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 4 2 (.triStar 2 0 (.triStar 3 0 (.failExc10 2 1 7 0x1858b289305 (.erase10 2 0 6 18 2 6 0x493207183 (.erase10 2 0 6 19 3 4 0x4c8183 (.failExc10 3 2 9 0x1d71361140c1c4 (.erase10 3 1 6 21 0 8 0x288697554192 (.erase10 3 1 6 21 3 9 0x1a5d548e2ca206 (.erase10 3 1 6 26 0 8 0x2c851a48a546 (.erase10 3 1 6 26 3 4 0x695506 (.triStar 26 2 (.erase10 2 0 7 18 2 4 0x4d21c6 (.erase10 2 0 8 18 3 6 0x4881c6103 (.failContra10 3 1 7 0x1a54e2d2206))))))))))))))))))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 3 2 (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 9 0x1759560b28c245 (.erase10 2 2 13 27 1 10 0x71d69941138f35b (.erase10 2 2 15 25 1 10 0x71d69044e64d6cf (.erase10 2 2 15 28 0 9 0x1044d75a7196cf (.erase10 2 2 16 27 0 9 0x1d71944e40d6cf (.failExc10 3 2 9 0x1c7584d140c1c4 (.erase10 3 0 9 25 1 6 0x6d93493c2 (.erase10 3 0 13 25 3 6 0x64f349142 (.erase10 2 2 16 28 3 8 0x68e7106d934f (.triStar 28 0 (.failExc10 4 0 9 0x1675b61128f302 (.failContra10 4 1 6 0x513207405))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c20_g1_ok :
    ∃ ts, checkModelList modelsShard0_c20_g1 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 3 2 (.triStar 2 0 (.failExc10 4 0 7 0x11719318582 (.failContra10 4 1 8 0x6d42d04881c5))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 3 2 (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 8 0x59854b28c245 (.erase10 2 2 13 27 1 9 0x1c65a41139b34f (.erase10 2 2 15 26 0 9 0xe45c65a35d6cf (.erase10 2 2 16 25 0 8 0x6996d139034f (.erase10 2 2 16 26 3 5 0x196913d0 (.triStar 26 0 (.failExc10 4 0 9 0x1665b55128f302 (.failContra10 4 1 6 0x48b4081c5))))))))))))))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1660b24c285 (.erase10 2 0 7 20 2 7 0x125081c6103 (.erase10 2 2 13 25 0 8 0x69c6d944f34e (.erase10 2 2 13 25 3 10 0x75a71b65140f34e (.triStar 13 1 (.triStar 25 1 (.erase10 2 2 13 26 0 8 0x69c6d944f38d (.erase10 2 2 13 27 3 5 0x116da64d (.triStar 27 0 (.erase10 2 2 14 25 3 6 0x45a6d938d (.triStar 25 1 (.erase10 2 2 14 26 1 5 0x1a45938d (.erase10 2 2 14 26 3 4 0x69938d (.erase10 2 2 15 25 0 5 0x1a44f64d (.erase10 2 2 15 26 1 5 0x1b3da38d (.erase10 2 2 15 27 0 4 0x6d93ce (.erase10 2 2 16 25 3 6 0x65140f38d (.triStar 25 0 (.erase10 2 2 16 26 3 5 0x1a45038d (.erase10 2 2 17 26 3 4 0x69140f (.triStar 26 1 (.erase10 2 2 17 27 3 6 0x6d140f38d (.failExc10 3 0 5 0x1544e6c2 (.failContra10 3 1 6 0x5d4347185)))))))))))))))))))))))))))))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 8 0x5d654b28c245 (.erase10 2 2 13 26 0 10 0x71b69d4113cd399 (.failExc10 3 0 7 0x176552ce242 (.failContra10 3 1 7 0x146921cd185)))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c20_g2_ok :
    ∃ ts, checkModelList modelsShard0_c20_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x1660c2ca245 (.erase10 2 0 7 19 2 7 0x124c81c6103 (.erase10 2 2 13 25 1 9 0x1a71b65140f34e (.erase10 2 2 13 25 3 10 0x75a71b65140f34e (.erase10 2 2 13 26 3 9 0x1c6da65140f38d (.erase10 2 2 13 27 1 7 0x1a65139b3cd (.erase10 2 2 13 27 3 7 0x1a65139b3cd (.triStar 27 0 (.failExc10 3 0 7 0x167182ce242 (.failContra10 3 1 6 0x4cc347185)))))))))))))))))),
    (.triStar 5 2 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 8 0x5565cb30a245 (.erase10 2 0 7 19 2 7 0x144c81c6103 (.failExc10 3 0 7 0x186962ce242 (.failContra10 3 1 7 0x1d4cd307185))))))))),
    (.triStar 5 2 (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 3 0 6 0x39d616242 (.failContra10 3 1 7 0x1c5131cd185)))))),
    (.failExc10 2 0 9 0x1349550918f345 (.failContra10 2 1 9 0x1759960b20e283))
  ], by decide +kernel⟩

private theorem certsShard0_c20_g3_ok :
    ∃ ts, checkModelList modelsShard0_c20_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x1551348918f345 (.failContra10 2 1 9 0x185d664b20e283))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c20` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c20_ok :
    ∃ ts, checkModelList modelsShard0_c20 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c20_g0_ok) certsShard0_c20_g1_ok) certsShard0_c20_g2_ok) certsShard0_c20_g3_ok

end ClassicalSchur.TriangleRamseyFour62
