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
# Mode-1 refutation certificates, shard 0, part 1 (chunks 5 to 8, 71 models, 777 `HTree` nodes)

Each theorem `certsShard0_cK_ok` checks the models of `modelsShard0_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard0_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard0_c5_g0_ok :
    ∃ ts, checkModelList modelsShard0_c5_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 5 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x1a6176491ce2c5 (.erase10 2 0 6 19 2 9 0x145524cd28f188 (.erase10 2 0 8 19 2 8 0x2863544954c8 (.erase10 2 0 13 18 3 8 0x51348a18f348 (.failExc10 3 1 9 0x1a6156c91d1204 (.failContra10 3 2 7 0x1348f2cd142))))))))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x512206103 (.failContra10 2 1 9 0x185d654c2ca245))),
    (.triStar 5 1 (.failExc10 2 0 6 0x513206103 (.failContra10 2 1 9 0x185d654c2ca245))),
    (.triStar 5 1 (.failExc10 2 0 6 0x513206103 (.failContra10 2 1 9 0x185d654c2ca245)))
  ], by decide +kernel⟩

private theorem certsShard0_c5_g1_ok :
    ∃ ts, checkModelList modelsShard0_c5_g1 ts = true :=
  ⟨[
    (.failExc10 4 0 9 0x1c69661038c282 (.failContra10 4 1 9 0x1d5522511931c5)),
    (.triStar 2 2 (.triStar 3 1 (.triStar 5 2 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 4 2 (.triStar 2 0 (.triStar 3 0 (.failExc10 2 1 7 0xc5d6295605 (.erase10 2 0 6 18 2 7 0x144881c6103 (.erase10 2 0 7 18 3 4 0x487184 (.failExc10 3 2 9 0x1d7184d140c1c4 (.erase10 3 1 6 20 2 9 0x176943892d2206 (.erase10 2 0 6 19 3 5 0x144c7183 (.erase10 2 0 7 18 1 4 0x4d21c6 (.triStar 7 2 (.failContra10 3 1 9 0xb24e597512206)))))))))))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 5 2 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.triStar 4 2 (.triStar 2 0 (.triStar 3 0 (.failExc10 2 1 6 0x3185d6285 (.failExc10 3 2 9 0x1b65849140c1c4 (.erase10 3 1 6 19 2 9 0x167543892d3188 (.erase10 2 0 7 20 2 6 0x513207184 (.erase10 3 1 6 20 2 10 0x59574e2c95084c6 (.erase10 2 0 8 20 3 6 0x5081c6103 (.failContra10 3 1 9 0x1574b24e513206)))))))))))))))),
    (.triStar 2 2 (.triStar 5 2 (.triStar 4 0 (.triStar 4 1 (.triStar 5 0 (.triStar 4 2 (.triStar 2 0 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 9 0x1759854b24c285 (.erase10 2 2 13 26 0 9 0xf40e65d71a35b (.erase10 2 2 17 26 3 7 0x1a6d140f38d (.triStar 26 0 (.failExc10 3 1 10 0x5dc5943892c64c8 (.failContra10 3 2 8 0x65549044c1c4)))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c5_g2_ok :
    ∃ ts, checkModelList modelsShard0_c5_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 7 0x1754c24b285 (.erase10 2 0 6 18 2 7 0x134881c6103 (.erase10 2 2 15 29 3 9 0x1975b6903513ce (.erase10 2 2 16 28 1 9 0xd45075c65b68e (.failExc10 3 1 7 0xc697196504 (.erase10 3 2 7 19 1 8 0x7583c9213487 (.erase10 2 0 6 18 1 6 0x4d22061c3 (.erase10 2 0 8 18 3 4 0x488184 (.failContra10 3 2 8 0x71d40f2481d2))))))))))))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x156165cc2ca245 (.erase10 2 0 6 20 2 7 0x135081c6103 (.erase10 2 2 13 28 3 9 0x1044d39d69c6d9 (.erase10 2 2 15 27 0 8 0x6996d03513ce (.erase10 2 2 15 28 3 8 0x69b71038d44f (.erase10 2 2 16 26 3 9 0x1c6da64f35140e (.erase10 2 2 16 29 3 8 0x35141a65d6dc (.failExc10 3 1 9 0x1a55748d30a184 (.erase10 3 2 7 19 1 8 0x3dc6095084c7 (.erase10 2 0 6 19 3 6 0x4c81c6103 (.triStar 19 1 (.erase10 2 0 8 20 3 4 0x508184 (.failContra10 3 2 8 0x750609513207)))))))))))))))))))),
    (.triStar 2 2 (.triStar 4 2 (.triStar 2 1 (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x1661754c2ca245 (.erase10 2 0 7 20 1 6 0x513207183 (.erase10 2 2 15 26 0 9 0x1c6dd45035a3ce (.erase10 2 2 17 26 1 8 0x6dd6903cd44e (.failExc10 3 1 8 0x7554cd30a184 (.erase10 3 0 11 28 1 6 0x71a44e2c5 (.erase10 3 0 14 24 3 4 0x611382 (.erase10 3 0 14 28 1 5 0x1c61138b (.erase10 3 0 17 28 3 6 0x71138b142 (.erase10 2 2 15 25 3 9 0x1075b3d944e71a (.failContra10 3 2 10 0x6d95d43d02091d2)))))))))))))))))))))),
    (.triStar 2 2 (.triStar 2 1 (.triStar 4 0 (.triStar 5 2 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 9 0x1655760c28b245 (.erase10 2 2 17 27 3 8 0x35045d71a65b (.failExc10 3 1 9 0x1d59528d313184 (.erase10 3 0 14 26 1 6 0x69744e2c2 (.erase10 2 2 14 25 0 8 0x35141d71a64e (.erase10 2 2 14 25 1 4 0x75a64e (.erase10 2 2 14 27 1 4 0x71b68e (.erase10 2 2 15 27 1 7 0x1970d45b3ce (.erase10 2 2 17 27 0 6 0x65b40f44e (.triStar 27 1 (.erase10 3 2 7 24 1 9 0x146526103c8247 (.erase10 3 2 8 24 3 8 0x5194901c9218 (.erase10 3 2 15 18 1 8 0x5184903c9207 (.erase10 3 2 15 25 0 6 0x6074993c9 (.erase10 2 2 15 29 3 5 0x1941d3ce (.erase10 2 2 16 29 3 6 0x7513503ce (.triStar 29 1 (.failContra10 3 2 7 0x1848840f247)))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c5_g3_ok :
    ∃ ts, checkModelList modelsShard0_c5_g3 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 2 (.triStar 4 0 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 7 0x1660c24b285 (.erase10 2 0 7 18 1 6 0x493207183 (.erase10 2 2 15 26 0 8 0x71b6903513ce (.erase10 2 2 15 27 1 6 0x69b40d3ce (.failExc10 3 1 8 0x59d4cd30a184 (.failContra10 3 2 9 0x1b5d44903c8247)))))))))))))),
    (.triStar 4 2 (.triStar 2 1 (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.triStar 2 0 (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 7 0x1660c24b285 (.erase10 2 2 13 28 0 8 0x6907516cd70e (.erase10 2 2 14 25 0 4 0x71b64e (.erase10 2 2 14 25 1 6 0x39d69c6d9 (.erase10 2 2 14 26 1 4 0x6da64e (.erase10 2 2 14 29 1 4 0x75c64e (.erase10 2 2 15 27 0 8 0x75c6d044f34e (.failExc10 3 1 8 0x30d19759c504 (.erase10 3 0 11 27 1 6 0x75b44b382 (.erase10 3 0 14 24 2 6 0x6d838b142 (.erase10 3 0 14 24 3 5 0x1b60e2c2 (.erase10 3 0 17 27 3 4 0x6d12c5 (.erase10 2 2 13 27 3 6 0x6d044f38d (.triStar 27 0 (.failExc10 4 0 7 0x1668c298382 (.failContra10 4 2 8 0x5d448f2c818d)))))))))))))))))))))))))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x4944cf286345 (.failContra10 2 1 9 0x195d858e20b243))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c5` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c5_ok :
    ∃ ts, checkModelList modelsShard0_c5 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c5_g0_ok) certsShard0_c5_g1_ok) certsShard0_c5_g2_ok) certsShard0_c5_g3_ok

private theorem certsShard0_c6_g0_ok :
    ∃ ts, checkModelList modelsShard0_c6_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 8 0x4d218f50d285 (.failContra10 2 1 8 0x65858e20b243)))))),
    (.triStar 5 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x51318f48d285 (.failContra10 2 1 7 0x86582d7583))))),
    (.failExc10 2 0 9 0x1349518f294345 (.failContra10 2 1 9 0x1765660e20b243)),
    (.triStar 5 0 (.triStar 5 2 (.triStar 2 1 (.triStar 2 0 (.triStar 4 2 (.failExc10 3 2 7 0x184dc40c1c4 (.erase10 3 1 9 18 2 10 0x69750b388549486 (.failExc10 5 0 8 0x718490309183 (.failContra10 5 1 9 0x1a5194ce20d1c2)))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c6_g1_ok :
    ∃ ts, checkModelList modelsShard0_c6_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 4 1 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 1 9 0x165585cb24c285 (.erase10 2 2 13 25 0 9 0x1b69c65140f38d (.erase10 2 2 13 27 0 8 0x71b65140f38d (.erase10 2 2 14 29 0 8 0x69d71940f38d (.erase10 2 2 16 26 0 6 0x6da65140d (.erase10 2 2 16 27 1 5 0xf65b690 (.failExc10 3 2 8 0x3076546d0604 (.failExc10 4 0 9 0x156d95d13cc242 (.erase10 4 1 7 18 2 9 0x1849468b20a407 (.erase10 4 1 7 22 0 7 0xa1d651841a (.erase10 4 1 7 22 2 8 0x59468b210287 (.erase10 4 1 7 24 0 9 0xb288592518407 (.erase10 4 1 7 26 0 7 0x1468b210287 (.erase10 4 1 8 18 3 8 0x2d021651a487 (.triStar 18 2 (.triStar 8 2 (.erase10 3 1 14 21 3 9 0x167554cb24818e (.erase10 3 1 14 22 3 8 0x54b58e488193 (.erase10 4 1 8 22 3 7 0x1668b40a207 (.triStar 22 0 (.erase10 3 1 6 22 0 7 0x1258e24b206 (.erase10 3 1 9 18 2 7 0x1648e2c9188 (.erase10 4 1 8 24 0 4 0x616207 (.erase10 4 1 8 24 3 5 0x182d6207 (.triStar 24 2 (.erase10 3 1 9 18 0 6 0x755389488 (.erase10 3 1 9 19 2 7 0x16393489188 (.erase10 3 1 11 18 0 5 0x132d2246 (.failContra10 4 1 6 0x61240b207))))))))))))))))))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 4 0 (.triStar 5 0 (.triStar 2 1 (.triStar 5 1 (.triStar 2 0 (.triStar 3 0 (.failExc10 2 1 9 0x165585cb24c285 (.erase10 2 2 13 25 0 9 0x1c6da65140f38d (.erase10 2 2 13 25 3 10 0x4503ce75c6da64d (.triStar 25 1 (.erase10 2 2 13 27 3 6 0x74d71b699 (.erase10 2 2 13 29 0 8 0x40f71d68e6cd (.erase10 2 2 13 29 3 4 0x75a64d (.triStar 29 1 (.erase10 2 2 14 25 0 8 0x69d65140f38d (.erase10 2 2 14 25 3 5 0x1b3d938d (.triStar 25 1 (.erase10 2 2 14 28 0 5 0x1c6d938d (.erase10 2 2 15 28 1 6 0x71140f38d (.failExc10 3 0 7 0x1870f34a142 (.failContra10 3 2 6 0x5d240c1c4)))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 0 (.triStar 3 2 (.triStar 5 0 (.triStar 5 2 (.triStar 2 1 (.triStar 5 1 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 1 8 0x24a3185d6545 (.erase10 2 2 13 25 0 8 0x6dd65140f38d (.erase10 2 2 13 25 1 7 0x1d65140f38d (.erase10 2 2 14 25 1 6 0x65140f38d (.erase10 2 2 14 26 3 9 0x1c69d65140f38d (.erase10 2 2 15 25 1 7 0x1d65140e3cd (.erase10 2 2 15 26 1 8 0x4506da75934f (.erase10 2 2 15 27 1 7 0xe69d6cf359 (.erase10 2 2 15 28 0 7 0x1a71039934f (.erase10 2 2 16 26 0 9 0x1141a71d6cf359 (.erase10 2 2 16 28 3 7 0x1d7193903cd (.failExc10 3 2 8 0x307419695484 (.erase10 3 1 6 23 0 9 0x1c5174ce2c9206 (.failExc10 4 0 7 0x1755944f302 (.erase10 4 1 8 22 3 10 0x61449620b290687 (.erase10 4 1 8 24 3 8 0x2c81d651a612 (.erase10 3 1 14 24 3 8 0x71760b24818e (.erase10 3 1 14 28 0 9 0x824e1985d4713 (.erase10 2 2 14 25 0 5 0x1c65140e (.erase10 2 2 14 27 3 6 0x68f70e6d9 (.erase10 2 2 14 29 3 5 0x1d3d938d (.triStar 29 0 (.erase10 3 1 14 19 3 5 0x17253386 (.triStar 19 0 (.erase10 2 2 13 26 1 4 0x69938d (.erase10 2 2 15 28 3 5 0xd71a3ce (.triStar 28 1 (.erase10 3 0 10 27 3 5 0x1b58f282 (.triStar 10 1 (.triStar 27 0 (.failContra10 3 1 5 0x184c818e)))))))))))))))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x144d53cd285 (.failContra10 2 1 9 0x1765858838b243))))
  ], by decide +kernel⟩

private theorem certsShard0_c6_g2_ok :
    ∃ ts, checkModelList modelsShard0_c6_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 6 0x3544d2285 (.failContra10 2 1 9 0x1865758838b243))))),
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x134943cd285 (.failContra10 2 1 9 0x196165c838b243)))),
    (.failExc10 2 0 9 0x154933ca194345 (.failContra10 2 1 9 0x166585c838b243)),
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x134943cd285 (.failContra10 2 1 9 0x1765858b20e243))))
  ], by decide +kernel⟩

private theorem certsShard0_c6_g3_ok :
    ∃ ts, checkModelList modelsShard0_c6_g3 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 2 (.triStar 3 1 (.failExc10 4 0 8 0x24f55d697442 (.failContra10 4 1 7 0x1864b210283))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 1 (.failExc10 2 1 7 0x17589318285 (.erase10 2 2 13 25 3 10 0x6da7597103d138d (.erase10 2 2 13 26 1 6 0x69140f38d (.erase10 2 2 13 29 3 8 0x40e35b69975c (.erase10 2 2 14 26 1 7 0x1d6903cd391 (.erase10 2 2 14 29 0 7 0x1a7503cd44e (.erase10 2 2 15 25 1 6 0x75968d38f (.erase10 2 2 16 25 0 7 0xf41975c39a (.failExc10 4 0 8 0x3c9697551742 (.failContra10 4 1 6 0x6582d0283)))))))))))))))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.failExc10 3 0 7 0x1a59c40e282 (.erase10 3 2 11 20 0 10 0x6d948f3465cb508 (.failExc10 4 0 9 0x1b61530f25d442 (.failContra10 4 1 8 0x7165102ca203))))))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 3 0 (.triStar 4 0 (.triStar 4 1 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.failExc10 2 1 9 0x1755824c2d6285 (.erase10 2 2 13 29 0 8 0x69944f75038d (.erase10 2 2 15 29 0 6 0x75140f38d (.erase10 2 2 16 25 3 8 0x71944f38d750 (.erase10 2 2 16 26 3 8 0x6d96913ce41d (.erase10 2 2 16 28 1 4 0x41a65c (.erase10 2 2 16 28 3 6 0x71d44f390 (.triStar 28 0 (.failExc10 4 0 9 0x1a61730f25c442 (.failContra10 4 1 7 0x154d02ca203))))))))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c6` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c6_ok :
    ∃ ts, checkModelList modelsShard0_c6 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c6_g0_ok) certsShard0_c6_g1_ok) certsShard0_c6_g2_ok) certsShard0_c6_g3_ok

private theorem certsShard0_c7_g0_ok :
    ∃ ts, checkModelList modelsShard0_c7_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 2 0 (.triStar 2 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 9 0x125154cf18d285 (.failExc10 4 1 9 0x185dd54b210283 (.erase10 4 0 6 28 2 10 0x49b6543cc25119c (.erase10 4 0 12 28 1 8 0x65470f246311 (.erase10 2 2 16 27 1 6 0x6dc450303 (.erase10 4 0 17 18 2 10 0x6d95123c918c711 (.erase10 4 0 17 27 1 8 0x3c96544916dc (.erase10 2 2 12 27 3 6 0x6d140c103 (.triStar 27 1 (.failExc10 5 0 8 0x65674940c1c2 (.failContra10 5 1 8 0x6084ce48d183))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0xa355513485 (.erase10 2 1 7 24 0 8 0x5d660e2c9207 (.erase10 2 1 9 24 0 6 0x60e2c8247 (.erase10 2 1 14 22 3 7 0x19598248387 (.erase10 2 1 14 23 3 9 0x1665760b248387 (.erase10 2 1 14 26 2 9 0x1759a64b2481ce (.failExc10 3 2 7 0x1850b213342 (.erase10 3 0 6 26 2 8 0x49b68c29018e (.erase10 3 0 10 18 3 7 0x1b49a40a18e (.erase10 3 0 10 21 1 9 0xc75b54a19239a (.erase10 3 0 10 26 2 4 0x68e286 (.erase10 3 0 10 27 3 7 0x1b68c40e18a (.erase10 3 0 12 18 1 8 0x55269030638a (.erase10 3 0 12 26 1 4 0x68e30a (.erase10 3 0 12 26 2 6 0x69038c286 (.erase10 3 0 12 29 1 8 0x7526c640e30a (.erase10 3 0 16 26 2 4 0x69038c (.failExc10 4 0 10 0x5954dd70f246311 (.failContra10 4 1 8 0x5d42c8690283))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 0 (.triStar 4 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.failExc10 2 0 9 0x154d250f18d285 (.erase10 2 1 7 22 0 8 0x61958e2c9207 (.erase10 2 1 7 24 2 7 0x1961638b247 (.erase10 2 1 7 24 3 10 0x20e2c9699617587 (.triStar 7 0 (.erase10 2 1 7 25 3 8 0x209399617587 (.triStar 7 2 (.erase10 2 1 7 26 2 7 0x92da5d6607 (.erase10 2 1 7 26 3 4 0x698587 (.erase10 2 1 8 22 0 7 0x18599389207 (.erase10 2 1 8 23 2 6 0x2585d6207 (.erase10 2 1 8 23 3 6 0x2585d6207 (.triStar 23 0 (.erase10 2 1 8 24 3 5 0x1a258207 (.erase10 2 1 8 25 3 6 0x5ce649207 (.triStar 8 0 (.erase10 2 1 9 23 3 6 0x6172c9207 (.erase10 2 1 9 24 3 4 0x60b248 (.erase10 2 1 11 25 2 5 0x195cb247 (.erase10 2 1 14 25 3 4 0x64e2c7 (.failExc10 3 0 7 0x1039d55c499 (.failContra10 3 1 6 0x611247144)))))))))))))))))))))))))))))))),
    (.triStar 2 1 (.triStar 3 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 5 0 (.triStar 2 2 (.triStar 4 2 (.failExc10 2 0 9 0x154944cf18d285 (.erase10 2 1 7 22 2 9 0x838b65a617587 (.erase10 2 1 7 24 0 8 0x65660e2c9207 (.erase10 2 1 7 25 2 8 0x24b6966585c7 (.erase10 2 1 8 22 0 5 0x81d9616 (.erase10 2 1 8 22 3 5 0x81d9616 (.triStar 8 2 (.erase10 2 1 8 23 2 7 0xb658397216 (.erase10 2 1 9 25 3 8 0x6995c91ce216 (.erase10 2 1 9 26 2 8 0x6976162c9207 (.failExc10 3 2 9 0x126584cf34b202 (.erase10 3 0 6 20 3 9 0x1d71458c40a18e (.erase10 3 0 6 22 2 6 0x59030e286 (.erase10 3 0 6 22 3 8 0x31d70e546594 (.triStar 6 1 (.erase10 3 0 12 22 3 5 0x1640e306 (.triStar 12 2 (.erase10 2 1 9 25 0 5 0x1958b1c9 (.triStar 25 2 (.failContra10 3 1 6 0x6da5c9144)))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c7_g1_ok :
    ∃ ts, checkModelList modelsShard0_c7_g1 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 4 1 (.triStar 5 2 (.triStar 5 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x135542d1385 (.failContra10 2 1 8 0x30a6585875c3)))))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x5124cb191385 (.failContra10 2 1 7 0xc1d85d6643))))))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 8 0x55348b191385 (.failContra10 2 1 7 0x1858d3171c3)))))),
    (.triStar 5 2 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 9 0x144d254644e2c5 (.failContra10 2 1 8 0x30a617587643)))))
  ], by decide +kernel⟩

private theorem certsShard0_c7_g2_ok :
    ∃ ts, checkModelList modelsShard0_c7_g2 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x125544c644e2c5 (.failContra10 2 1 9 0x1961758d30a1c3)),
    (.triStar 4 2 (.triStar 2 0 (.failExc10 3 0 9 0x1655b64c290382 (.failContra10 3 1 7 0x175124481c5)))),
    (.triStar 5 2 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 2 1 8 0x5d654c24b285 (.erase10 2 0 7 20 2 6 0x513207183 (.failExc10 3 0 7 0x1765530e282 (.failContra10 3 1 7 0x1121a5121c5))))))))))),
    (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 3 0 7 0x1671830e282 (.failContra10 3 1 7 0x1d4d24481c5)))))
  ], by decide +kernel⟩

private theorem certsShard0_c7_g3_ok :
    ∃ ts, checkModelList modelsShard0_c7_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 3 0 7 0x1869630e282 (.failContra10 3 1 7 0x1d5134481c5))))),
    (.triStar 5 2 (.triStar 4 2 (.triStar 2 0 (.triStar 5 1 (.failExc10 3 0 6 0x39d616282 (.failContra10 3 1 8 0x7142514c81c5)))))),
    (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 7 0x1251318f345 (.failContra10 2 1 9 0x1865758938b1c4)))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x49550d2863c5 (.failContra10 2 1 7 0x1660b24e1c4)))))))
  ], by decide +kernel⟩

private theorem certsShard0_c7_g4_ok :
    ∃ ts, checkModelList modelsShard0_c7_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x5524cd2863c5 (.failContra10 2 1 7 0x195ce2c91c4))))))),
    (.triStar 5 2 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 9 0x1455218d2933c5 (.failContra10 2 1 8 0x24b1d7599604))))),
    (.triStar 4 2 (.failExc10 2 1 6 0x617448143 (.failContra10 2 2 9 0x1d71b68f34b1c4))),
    (.triStar 4 2 (.failExc10 2 1 6 0x658448143 (.failContra10 2 2 9 0x1d71b68f34b1c4)))
  ], by decide +kernel⟩

private theorem certsShard0_c7_g5_ok :
    ∃ ts, checkModelList modelsShard0_c7_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 1 6 0x658448143 (.failContra10 2 2 9 0x1d71b68f34b1c4)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c7` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c7_ok :
    ∃ ts, checkModelList modelsShard0_c7 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c7_g0_ok) certsShard0_c7_g1_ok) certsShard0_c7_g2_ok) certsShard0_c7_g3_ok) certsShard0_c7_g4_ok) certsShard0_c7_g5_ok

private theorem certsShard0_c8_g0_ok :
    ∃ ts, checkModelList modelsShard0_c8_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 2 0 (.failExc10 3 0 9 0x1959528935b3c2 (.failContra10 3 1 7 0x175122c8185)))),
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x9295616305 (.erase10 2 2 13 25 3 9 0x1c6dd65139034f (.triStar 25 1 (.erase10 2 2 13 26 0 8 0x69d6ce40f64d (.erase10 2 2 13 26 3 7 0xe3dd6da64d (.triStar 26 1 (.erase10 2 2 13 28 3 8 0x44e71b68f64d (.triStar 28 0 (.erase10 2 2 14 25 1 8 0x69c65044f38d (.erase10 2 2 14 25 3 5 0x1d3ce64d (.triStar 25 0 (.erase10 2 2 14 27 3 6 0x74f6ce64d (.erase10 2 2 15 27 3 4 0x6cf38d (.triStar 27 1 (.failExc10 3 0 5 0x173cd642 (.failContra10 3 1 6 0x49a38b205))))))))))))))))))))))),
    (.triStar 2 2 (.triStar 4 2 (.failExc10 3 0 9 0x1669828935c3c2 (.failContra10 3 1 7 0x1d4ce2c6205)))),
    (.triStar 2 2 (.triStar 4 2 (.failExc10 3 0 9 0x1859c68a24f342 (.failContra10 3 1 7 0x1d4ce2c6205))))
  ], by decide +kernel⟩

private theorem certsShard0_c8_g1_ok :
    ∃ ts, checkModelList modelsShard0_c8_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 5 2 (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 1 7 0x17589295305 (.erase10 2 2 13 25 0 6 0x6d93ce40d (.erase10 2 2 13 25 1 9 0x1c6dd6513903cd (.erase10 2 2 13 26 1 7 0x103db75a359 (.erase10 2 2 13 26 3 9 0x1b69d6513903cd (.erase10 2 2 13 27 1 6 0x75b3d064d (.erase10 2 2 13 28 0 6 0x3dc6d064d (.erase10 2 2 13 28 3 5 0x1d35c699 (.triStar 28 1 (.erase10 2 2 13 29 3 6 0x41a6cf74d (.erase10 2 2 14 28 0 6 0x3dd71938d (.failExc10 3 0 4 0x616342 (.failContra10 3 1 5 0x1370e205))))))))))))))))))))),
    (.failExc10 3 0 9 0x156d93892d7442 (.failContra10 3 1 9 0x1859418a34c684)),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 8 0x55758a24c2c5 (.erase10 2 2 13 26 0 10 0x75969b70f391350 (.failExc10 3 0 7 0x156d72512c2 (.failContra10 3 1 7 0x1869628d304))))))))),
    (.triStar 5 0 (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.failExc10 3 0 8 0x5da70b251382 (.failContra10 3 1 8 0x5564cd28c184))))))
  ], by decide +kernel⟩

private theorem certsShard0_c8_g2_ok :
    ∃ ts, checkModelList modelsShard0_c8_g2 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 7 0x1858b289305 (.erase10 2 2 13 25 3 10 0x6dc75a64f391350 (.erase10 2 2 13 27 1 8 0x65c69b44e40d (.erase10 2 2 13 28 0 8 0x6dd69139035c (.failExc10 3 0 8 0x6d574e2c9442 (.failContra10 3 1 6 0x34c5dc584)))))))))))),
    (.triStar 4 2 (.failExc10 2 1 6 0x6172c8143 (.failContra10 2 2 9 0x1d71b69140c1c4))),
    (.triStar 4 2 (.failExc10 2 1 6 0x6582c8143 (.failContra10 2 2 9 0x1d71b69140c1c4))),
    (.triStar 4 2 (.failExc10 2 1 6 0x6582c8143 (.failContra10 2 2 9 0x1d71b69140c1c4)))
  ], by decide +kernel⟩

private theorem certsShard0_c8_g3_ok :
    ∃ ts, checkModelList modelsShard0_c8_g3 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 4 2 (.triStar 2 0 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x1759854b28c245 (.erase10 2 2 13 25 1 10 0x75c6996d140e34f (.failExc10 3 0 7 0x1665528d242 (.failContra10 3 1 8 0x5d448e2c8185))))))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.triStar 2 0 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 9 0x1755858b28c245 (.erase10 2 2 13 27 3 8 0x71a65b44e34f (.erase10 2 2 13 29 0 10 0x71b75a65140e34f (.erase10 2 2 14 27 1 8 0x71b69140d3ce (.erase10 2 2 14 29 3 9 0x1b75a65140d38f (.erase10 2 2 15 27 1 5 0x1d6cd3ce (.erase10 2 2 15 28 1 5 0xd71b68f (.failExc10 3 0 7 0x1c6982893c2 (.failContra10 3 1 7 0x849d4ce185))))))))))))))))),
    (.triStar 5 2 (.triStar 4 2 (.triStar 2 0 (.failExc10 3 0 7 0xd25c698582 (.failContra10 3 1 8 0x7544ce2c8185))))),
    (.triStar 3 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 1 8 0x28c257598545 (.erase10 2 2 13 28 0 10 0x69975c6d140e34f (.erase10 2 2 14 27 0 9 0x1a75945035b38f (.erase10 2 2 14 28 3 5 0xd75b39c (.failExc10 3 0 9 0x1675b60d28f242 (.failContra10 3 1 7 0x1721c4ce185))))))))))))
  ], by decide +kernel⟩

private theorem certsShard0_c8_g4_ok :
    ∃ ts, checkModelList modelsShard0_c8_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.triStar 4 0 (.triStar 3 2 (.failExc10 2 1 7 0x155ca24c2c5 (.erase10 2 2 13 26 0 9 0x1b65c69140e34f (.failExc10 3 0 7 0x1b5d13892c2 (.erase10 3 1 6 24 3 8 0x30d19649851a (.erase10 3 1 6 26 2 5 0x1831a346 (.erase10 3 1 7 18 2 8 0x49468a34c1c6 (.erase10 3 1 10 24 2 8 0x49a60c28718d (.erase10 3 1 13 20 0 8 0x58a1d250660d (.failExc10 4 1 10 0x59d5524d02ca1c8 (.failContra10 4 2 8 0x65b38950d183)))))))))))))))))),
    (.triStar 4 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 5 2 (.triStar 5 1 (.triStar 2 0 (.triStar 4 0 (.failExc10 2 1 7 0x1655730b245 (.erase10 2 2 13 26 0 10 0x7196da75140e34f (.failExc10 3 0 8 0x65755138b242 (.erase10 3 1 6 22 2 8 0x51a48734c586 (.erase10 3 1 7 20 2 10 0x61469648a34c1c6 (.erase10 2 0 6 19 1 7 0x144c81c6103 (.erase10 3 1 7 24 3 9 0x1851648d28c187 (.erase10 3 1 10 20 3 9 0x1a59250d30a1c6 (.erase10 3 1 10 24 2 9 0x1869458634c1ca (.failExc10 4 2 9 0x1969548e349183 (.erase10 4 1 7 19 2 5 0xa6144c7 (.erase10 2 0 6 19 3 4 0x4c7183 (.triStar 19 2 (.erase10 2 0 8 20 3 6 0x5081c6103 (.failContra10 4 1 5 0x1820750a))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 3 0 (.triStar 5 0 (.triStar 5 1 (.triStar 4 0 (.failExc10 2 1 9 0x156165cb28c245 (.failContra10 2 2 10 0x6da75c38d45064f))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard0_c8` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard0_c8_ok :
    ∃ ts, checkModelList modelsShard0_c8 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard0_c8_g0_ok) certsShard0_c8_g1_ok) certsShard0_c8_g2_ok) certsShard0_c8_g3_ok) certsShard0_c8_g4_ok

end ClassicalSchur.TriangleRamseyFour62
