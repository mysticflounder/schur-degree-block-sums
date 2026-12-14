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
# Mode-1 refutation certificates, shard 4, part 12 (chunks 34 to 36, 79 models, 559 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c34_g0_ok :
    ∃ ts, checkModelList modelsShard4_c34_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 2 (.triStar 6 2 (.triStar 4 1 (.failExc10 2 0 6 0x55938c2c9 (.failContra10 2 1 6 0x5cd4cf1c6)))))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x6562ca143 (.failContra10 2 1 6 0x50c5cd207)))),
    (.triStar 5 2 (.triStar 7 2 (.triStar 9 1 (.triStar 4 2 (.triStar 6 2 (.triStar 9 0 (.failExc10 2 0 5 0x1648e306 (.failContra10 2 1 5 0x184cf345)))))))),
    (.triStar 8 1 (.triStar 9 2 (.failExc10 2 0 7 0x1551944d286 (.failContra10 2 2 6 0x610247144))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g1_ok :
    ∃ ts, checkModelList modelsShard4_c34_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 2 (.triStar 5 2 (.triStar 9 2 (.triStar 3 1 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 9 0x1551648e30b290 (.failContra10 2 1 5 0x174cf343))))))))),
    (.triStar 9 2 (.failExc10 2 0 6 0x6562ca143 (.failContra10 2 1 6 0x5d534c207))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1959448d30b283 (.failContra10 2 1 6 0x5d53ce185))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 5 0x1748c2c8 (.failContra10 2 2 6 0x59544f38d)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g2_ok :
    ∃ ts, checkModelList modelsShard4_c34_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 1 (.triStar 8 1 (.triStar 9 1 (.triStar 10 1 (.triStar 4 0 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 2 6 0x51338d44f)))))))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 1 6 0x54d2481c6)))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x58b60c143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 7 1 (.triStar 4 2 (.triStar 8 1 (.triStar 10 1 (.failExc10 2 0 5 0x1854c2c3 (.failContra10 2 1 6 0x58d2481c6))))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g3_ok :
    ∃ ts, checkModelList modelsShard4_c34_g3 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 1 6 0x48d2481c6)))))),
    (.triStar 2 2 (.triStar 8 2 (.triStar 10 2 (.failExc10 4 0 7 0x1749038b247 (.failContra10 4 1 6 0x61344c183))))),
    (.triStar 10 1 (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 1 6 0x48d2481c6)))))),
    (.triStar 9 1 (.triStar 6 1 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 0 6 0x59434c103 (.failContra10 2 2 5 0x134913ca))))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g4_ok :
    ∃ ts, checkModelList modelsShard4_c34_g4 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 2 0 (.failExc10 3 0 6 0x5d440e247 (.failContra10 3 1 6 0x59534c185)))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x59434b103 (.failContra10 2 2 7 0x1255044f38a))))),
    (.triStar 5 0 (.triStar 10 0 (.triStar 4 2 (.triStar 8 2 (.triStar 8 0 (.failExc10 2 0 6 0x61640e247 (.failContra10 2 1 5 0x15491343))))))),
    (.triStar 7 2 (.triStar 9 1 (.triStar 5 1 (.triStar 10 1 (.triStar 4 2 (.failExc10 2 0 5 0x185cc2c3 (.failContra10 2 1 6 0x59438d206)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g5_ok :
    ∃ ts, checkModelList modelsShard4_c34_g5 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 8 0 (.triStar 5 1 (.triStar 9 1 (.triStar 4 2 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 1 6 0x5d538d1c6))))))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 5 0x1758c2c3 (.failContra10 2 1 5 0x1548e346))))))),
    (.triStar 6 0 (.triStar 5 1 (.triStar 9 1 (.triStar 10 1 (.triStar 4 2 (.failExc10 2 0 5 0x185cc2c3 (.failContra10 2 1 6 0x59238d207))))))),
    (.triStar 5 1 (.triStar 9 1 (.triStar 4 2 (.triStar 10 1 (.triStar 7 2 (.failExc10 2 0 5 0x185cc2c3 (.failContra10 2 1 6 0x59238d206)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g6_ok :
    ∃ ts, checkModelList modelsShard4_c34_g6 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 9 1 (.triStar 10 1 (.triStar 4 2 (.failExc10 2 0 5 0x185cc2c3 (.failContra10 2 1 6 0x58e207185)))))),
    (.triStar 6 1 (.failExc10 2 0 6 0x55334b103 (.failContra10 2 1 6 0x58e207185))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 6 2 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 6 0x61540b287 (.failContra10 2 1 5 0x16491343))))))),
    (.triStar 6 2 (.triStar 9 1 (.triStar 10 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 1 6 0x5d438d207)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c34_g7_ok :
    ∃ ts, checkModelList modelsShard4_c34_g7 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 10 1 (.triStar 4 2 (.triStar 8 0 (.triStar 5 1 (.failExc10 2 0 5 0x185cc2c3 (.failContra10 2 1 6 0x55238d1c6))))))),
    (.triStar 8 1 (.failExc10 2 0 6 0x5d534c103 (.failContra10 2 1 6 0x50e207185))),
    (.triStar 6 1 (.failExc10 2 0 6 0x59434b103 (.failContra10 2 1 6 0x48e207185))),
    (.triStar 2 0 (.triStar 6 0 (.triStar 9 2 (.failExc10 3 0 6 0x550288182 (.failContra10 3 1 6 0x59744d305)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c34` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c34_ok :
    ∃ ts, checkModelList modelsShard4_c34 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c34_g0_ok) certsShard4_c34_g1_ok) certsShard4_c34_g2_ok) certsShard4_c34_g3_ok) certsShard4_c34_g4_ok) certsShard4_c34_g5_ok) certsShard4_c34_g6_ok) certsShard4_c34_g7_ok

private theorem certsShard4_c35_g0_ok :
    ∃ ts, checkModelList modelsShard4_c35_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 8 1 (.triStar 3 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 7 0x154cd38c2c3 (.failContra10 2 2 5 0x175113c9))))))),
    (.triStar 8 1 (.triStar 4 0 (.triStar 7 0 (.triStar 9 0 (.triStar 5 2 (.failExc10 2 0 6 0x61540b286 (.failContra10 2 1 5 0x16491343))))))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 3 0 6 0x5d638b282 (.failContra10 3 1 6 0x48d54f207)))),
    (.triStar 4 0 (.triStar 6 0 (.triStar 3 0 (.triStar 10 0 (.failExc10 2 0 6 0x5cb185103 (.failContra10 2 1 5 0x1848d307))))))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g1_ok :
    ∃ ts, checkModelList modelsShard4_c35_g1 ts = true :=
  ⟨[
    (.triStar 7 2 (.failExc10 2 0 6 0x5cb185103 (.failContra10 2 1 6 0x48c58d248))),
    (.triStar 6 2 (.triStar 8 2 (.triStar 10 1 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 5 0x1848e307 (.failContra10 2 1 5 0x164cf343))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 1 (.triStar 7 0 (.triStar 10 2 (.failExc10 2 1 5 0x1748d308 (.failContra10 2 2 6 0x4d444f38a))))))),
    (.triStar 7 2 (.failExc10 2 0 6 0x58b185103 (.failContra10 2 1 6 0x48d5cc248)))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g2_ok :
    ∃ ts, checkModelList modelsShard4_c35_g2 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 4 2 (.triStar 8 1 (.triStar 6 1 (.failExc10 2 0 5 0x1858c2c3 (.failContra10 2 1 6 0x54e207185)))))),
    (.triStar 4 0 (.failExc10 2 1 6 0x48e50f1c6 (.failContra10 2 2 6 0x553450248))),
    (.triStar 7 1 (.triStar 4 2 (.triStar 8 1 (.triStar 10 1 (.triStar 4 0 (.triStar 9 1 (.failExc10 2 0 5 0x1754d303 (.failContra10 2 2 5 0x134913cb)))))))),
    (.triStar 5 1 (.triStar 10 1 (.triStar 11 1 (.triStar 4 2 (.failExc10 2 0 5 0x1758d303 (.failContra10 2 1 6 0x54e2481c6))))))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g3_ok :
    ∃ ts, checkModelList modelsShard4_c35_g3 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 11 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 5 0x1758d303 (.failContra10 2 1 6 0x50e2481c6)))))),
    (.triStar 2 2 (.triStar 6 1 (.failExc10 4 0 6 0x54c4902c7 (.failContra10 4 1 6 0x5d344d183)))),
    (.triStar 10 1 (.triStar 11 1 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 0 5 0x1758d303 (.failContra10 2 1 6 0x48e2481c6)))))),
    (.triStar 9 1 (.triStar 6 1 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 0 6 0x59438d103 (.failContra10 2 2 5 0x134913ca))))))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g4_ok :
    ∃ ts, checkModelList modelsShard4_c35_g4 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 5 0 (.triStar 4 2 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 6 0x5d440c2c7 (.failContra10 2 1 5 0x15491383))))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 7 0 (.triStar 3 1 (.triStar 3 0 (.failExc10 2 1 5 0x1748d308 (.failContra10 2 2 6 0x51544f38b))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 7 0 (.triStar 5 1 (.failExc10 2 1 5 0x1648d308 (.failContra10 2 2 6 0x4d444f38b))))))),
    (.triStar 4 2 (.triStar 8 1 (.triStar 9 1 (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 5 0x1754d303 (.failContra10 2 2 6 0x49345038b)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g5_ok :
    ∃ ts, checkModelList modelsShard4_c35_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 2 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x1754d303 (.failContra10 2 1 6 0x50e2481c6)))))),
    (.triStar 11 2 (.failExc10 2 0 6 0x54c5cd143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 5 0x1654d303 (.failContra10 2 1 5 0x1448f386))))))),
    (.triStar 4 0 (.triStar 5 1 (.triStar 4 2 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 5 0x1758d303 (.failContra10 2 1 6 0x5523ce207)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g6_ok :
    ∃ ts, checkModelList modelsShard4_c35_g6 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x51238c103 (.failContra10 2 1 6 0x54f207185))),
    (.triStar 7 1 (.triStar 10 1 (.triStar 4 0 (.triStar 4 2 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x1654e343 (.failContra10 2 2 5 0x134913cb)))))))),
    (.triStar 8 1 (.triStar 4 2 (.triStar 9 1 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 5 0x1650e343 (.failContra10 2 2 5 0x1349140b)))))))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x1654e343 (.failContra10 2 1 6 0x50f2481c6))))))
  ], by decide +kernel⟩

private theorem certsShard4_c35_g7_ok :
    ∃ ts, checkModelList modelsShard4_c35_g7 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x1550f383 (.failContra10 2 2 5 0x1349140b)))))))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1d69859138c283 (.failContra10 2 1 6 0x6d93cd144))),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 9 0x1675a60a44e303 (.failContra10 2 1 7 0x156d924f344)))),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 9 0x1875a58e44c283 (.failContra10 2 1 7 0x1b65234f184))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c35` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c35_ok :
    ∃ ts, checkModelList modelsShard4_c35 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c35_g0_ok) certsShard4_c35_g1_ok) certsShard4_c35_g2_ok) certsShard4_c35_g3_ok) certsShard4_c35_g4_ok) certsShard4_c35_g5_ok) certsShard4_c35_g6_ok) certsShard4_c35_g7_ok

private theorem certsShard4_c36_g0_ok :
    ∃ ts, checkModelList modelsShard4_c36_g0 ts = true :=
  ⟨[
    (.failExc10 3 0 9 0x1859c6cc2903c4 (.failContra10 3 1 9 0x1d4d25d12c7182)),
    (.triStar 3 0 (.failExc10 2 0 9 0x1d69859138c283 (.failContra10 2 2 6 0x71740b144))),
    (.triStar 2 0 (.triStar 2 1 (.triStar 5 1 (.triStar 5 2 (.triStar 4 0 (.triStar 2 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 1 7 0x1b6533cd1c3 (.erase10 2 0 6 22 2 10 0x29138c75a616486 (.erase10 2 0 6 24 1 8 0x44e75a586612 (.erase10 2 0 10 18 2 10 0x75a59844e30a486 (.erase10 2 0 12 18 1 8 0x75a49138a306 (.failExc10 4 0 9 0x1a59c64e290345 (.erase10 4 2 12 24 3 5 0x1848c182 (.triStar 24 1 (.erase10 2 0 10 22 3 8 0x68e58a612306 (.triStar 22 2 (.failExc10 5 0 8 0x7576d13cc2c4 (.failContra10 5 1 7 0x14709210283)))))))))))))))))))),
    (.failExc10 2 0 9 0x1d6985903cc283 (.failContra10 2 1 9 0x1b6534912c7185))
  ], by decide +kernel⟩

private theorem certsShard4_c36_g1_ok :
    ∃ ts, checkModelList modelsShard4_c36_g1 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 1 9 0x1b6554cf3491c3 (.failContra10 2 2 6 0x5d42c8144))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 3 1 (.triStar 5 2 (.triStar 2 1 (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.failExc10 2 2 9 0x1c5d5511289204 (.erase10 2 0 11 24 2 9 0x1d6926103cd2c6 (.erase10 2 0 11 26 3 8 0x7526063cd2da (.erase10 2 0 13 29 3 8 0x75a4982cf18d (.erase10 2 0 15 22 1 9 0x1d59a4902cd18f (.erase10 2 0 15 29 2 5 0x1d68b3cd (.erase10 2 0 16 24 1 8 0x69260b40d18f (.erase10 2 0 16 24 2 7 0x1d4982d03c6 (.erase10 2 1 7 25 0 7 0x1b64e307143 (.erase10 2 1 14 19 0 7 0x1b4ce307143 (.failExc10 3 1 9 0x1d5d44912c8182 (.erase10 3 0 7 22 2 8 0x61b4ca3163c7 (.erase10 3 0 7 24 2 8 0x6d360a40f307 (.erase10 3 0 7 24 3 8 0x71b4ca310607 (.erase10 3 0 7 27 3 8 0x71031b58f607 (.triStar 27 2 (.erase10 2 1 12 19 2 6 0x65338c1c3 (.failContra10 3 0 5 0x1360f307)))))))))))))))))))))))))),
    (.triStar 4 2 (.failExc10 2 1 6 0x653307143 (.failContra10 2 2 9 0x1c5d5511289204))),
    (.failExc10 3 0 9 0x1c6576d03cd2c2 (.failContra10 3 1 9 0x1549818c25a384))
  ], by decide +kernel⟩

private theorem certsShard4_c36_g2_ok :
    ∃ ts, checkModelList modelsShard4_c36_g2 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 1 (.triStar 3 0 (.triStar 5 0 (.triStar 5 2 (.triStar 4 1 (.failExc10 2 1 8 0x49a58d18f284 (.erase10 2 2 7 19 1 10 0x55d4d850b248407 (.erase10 2 2 7 21 1 9 0x82d0753615507 (.erase10 2 2 7 24 0 9 0x154d42482d8407 (.erase10 2 2 8 19 0 10 0x55d4c920b510607 (.erase10 2 2 8 20 1 8 0x75360b414207 (.erase10 2 2 8 21 0 9 0x1d55460b250207 (.erase10 2 2 8 21 3 8 0x6135542c9207 (.erase10 2 2 8 24 1 5 0x7553608 (.erase10 2 2 9 19 0 6 0x613409207 (.erase10 2 2 9 19 3 8 0x51360b409207 (.erase10 2 2 9 21 0 8 0x2dd418553248 (.failExc10 3 0 7 0x1c61a3503c2 (.failContra10 3 1 7 0x1255918e244)))))))))))))))))))),
    (.triStar 2 2 (.triStar 3 2 (.triStar 4 2 (.triStar 3 1 (.triStar 5 2 (.triStar 4 0 (.triStar 2 1 (.triStar 3 0 (.triStar 4 1 (.triStar 5 0 (.failExc10 2 0 9 0x1a75849138c185 (.erase10 2 2 7 20 0 9 0x1c5d44c92102c7 (.erase10 2 2 7 21 0 8 0x5155d34082c7 (.erase10 2 2 7 21 1 8 0x40b1d4717553 (.erase10 2 2 8 19 0 8 0x51c5d02c81d3 (.erase10 2 2 8 28 3 7 0xb20751c5d3 (.erase10 2 2 9 19 1 8 0x5174d020b247 (.erase10 2 2 16 20 3 7 0x175132102c7 (.failExc10 3 1 9 0x147525d120b182 (.erase10 3 0 12 28 2 7 0x1b7103cc144 (.erase10 3 0 16 24 2 7 0x1b6103cc144 (.erase10 3 2 7 22 3 9 0xe34a6995531d6 (.triStar 22 1 (.erase10 2 2 7 23 1 6 0x2144cb5c7 (.erase10 2 2 7 28 0 6 0x51c2c8407 (.erase10 2 2 8 28 1 5 0x13408707 (.triStar 8 0 (.erase10 2 2 9 20 3 6 0x5102c8247 (.erase10 2 2 9 23 0 5 0x132d7247 (.erase10 2 2 11 28 3 6 0x70940b207 (.triStar 11 1 (.erase10 3 0 12 27 3 4 0x71b305 (.erase10 3 0 15 24 1 5 0x1b60f304 (.erase10 3 0 15 28 3 4 0x70f304 (.triStar 15 1 (.erase10 2 2 8 20 0 6 0x5d424b21c (.erase10 2 2 8 23 3 5 0x13217507 (.erase10 2 2 9 20 0 4 0x509207 (.triStar 20 1 (.erase10 2 2 9 23 3 6 0x5d02c9207 (.triStar 23 1 (.erase10 2 2 16 23 3 4 0x5d02c9 (.erase10 3 0 16 24 3 4 0x6103c5 (.triStar 24 1 (.triStar 23 0 (.erase10 2 2 8 19 3 5 0x13414207 (.erase10 2 2 11 19 3 4 0x4cb207 (.triStar 11 1 (.failContra10 3 2 7 0x1955338d1c9))))))))))))))))))))))))))))))))))))))))))))))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 2 2 (.triStar 2 1 (.triStar 4 1 (.triStar 3 0 (.failExc10 2 2 9 0x155184ca2111c5 (.failExc10 3 1 9 0x1449d18b218442 (.erase10 3 2 10 26 1 9 0x156d368938d1ca (.erase10 3 2 14 21 1 8 0x6d369528d1ce (.failExc10 4 0 7 0x1a61b44e343 (.erase10 4 2 9 28 0 10 0x55959428f20c25c (.erase10 2 1 14 22 0 6 0x59c38c243 (.erase10 4 2 12 21 1 10 0x6565153ca20970c (.erase10 4 2 12 22 0 8 0x3c865550c59c (.erase10 2 1 9 22 3 6 0x58e309103 (.erase10 3 2 7 21 1 8 0x4d569628e1c9 (.erase10 3 2 7 22 0 6 0x4d5389587 (.erase10 3 2 9 19 0 6 0x29a5874c9 (.erase10 3 2 10 19 1 7 0x1358d38a247 (.failExc10 5 0 7 0x124cb18a1c3 (.failContra10 5 1 9 0x1471b60844d304)))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 5 1 (.triStar 5 2 (.triStar 2 0 (.triStar 3 2 (.triStar 4 2 (.triStar 5 0 (.failExc10 2 2 9 0x157145d024b204 (.erase10 2 1 6 19 0 9 0xd28f65b593486 (.erase10 2 1 6 19 2 9 0xd28f65b593486 (.erase10 2 1 7 18 0 9 0x1359b48d3ca1c6 (.erase10 2 1 7 18 2 9 0x1959b48d3ca1c6 (.failExc10 3 0 9 0x197176d034f2c2 (.erase10 3 1 6 21 0 4 0x553486 (.erase10 3 1 6 21 3 9 0x1a61548938c1c6 (.erase10 3 1 6 24 3 7 0x1561224c1c6 (.triStar 6 0 (.erase10 3 1 6 26 2 6 0x38c4da606 (.erase10 3 1 6 26 3 8 0x55268c24e1c6 (.erase10 3 1 7 19 0 8 0x55368c24e1c6 (.erase10 3 1 7 21 2 5 0x154d21c6 (.erase10 3 1 7 24 2 5 0x184d21c6 (.erase10 3 1 7 26 2 5 0x1239a1c6 (.erase10 3 1 9 18 3 5 0x1a2521c6 (.erase10 3 1 9 24 0 5 0x12318247 (.erase10 3 1 9 24 3 5 0x183891c6 (.triStar 9 2 (.erase10 2 0 12 29 3 5 0x1d611303 (.triStar 29 2 (.failContra10 3 1 5 0xc5521c6)))))))))))))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c36_g3_ok :
    ∃ ts, checkModelList modelsShard4_c36_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x1d61244c185 (.failContra10 2 1 9 0x136d95873cd283)))),
    (.failExc10 3 0 9 0x174d940f1dc305 (.failContra10 3 1 9 0x1d6144912c8182)),
    (.failExc10 4 0 9 0x1d6d76113cc2c3 (.failContra10 4 1 9 0x1655c4ca2501c5))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c36` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c36_ok :
    ∃ ts, checkModelList modelsShard4_c36 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c36_g0_ok) certsShard4_c36_g1_ok) certsShard4_c36_g2_ok) certsShard4_c36_g3_ok

end ClassicalSchur.TriangleRamseyFour62
