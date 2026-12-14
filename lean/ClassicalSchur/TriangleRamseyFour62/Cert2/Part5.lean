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
# Mode-1 refutation certificates, shard 2, part 5 (chunks 9 to 10, 58 models, 395 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c9_g0_ok :
    ∃ ts, checkModelList modelsShard2_c9_g0 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 5 1 (.triStar 6 1 (.triStar 2 0 (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 5 2 (.triStar 3 2 (.triStar 5 0 (.triStar 6 2 (.failExc10 4 1 8 0x6536c91ce2cf (.erase10 4 0 8 20 3 5 0x1c511203 (.triStar 20 2 (.failExc10 3 1 8 0x71348a1d03c8 (.erase10 3 2 13 20 3 6 0x511349185 (.triStar 20 0 (.erase10 3 2 17 24 3 4 0x611345 (.triStar 17 0 (.failContra10 4 2 6 0x61034c182)))))))))))))))))))),
    (.triStar 2 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 2 0 (.triStar 2 2 (.triStar 3 0 (.triStar 4 2 (.triStar 4 0 (.triStar 5 2 (.triStar 3 2 (.triStar 6 0 (.triStar 6 2 (.failExc10 3 1 8 0x6d850f1d0288 (.erase10 3 0 11 22 2 6 0x65630b384 (.erase10 3 0 12 22 3 6 0x58e30b102 (.triStar 12 2 (.triStar 22 2 (.erase10 3 0 12 28 1 6 0x70e58c2c2 (.erase10 3 0 14 28 3 4 0x70e302 (.triStar 28 2 (.erase10 3 2 9 21 1 7 0x15491349185 (.erase10 3 2 9 21 3 4 0x552245 (.triStar 9 0 (.erase10 3 2 13 18 3 6 0x491349185 (.triStar 18 0 (.failExc10 2 1 8 0x5d828d316395 (.erase10 2 0 8 18 2 6 0x4d2408503 (.failExc10 4 0 5 0x1b491203 (.failContra10 4 1 5 0x1a58f2c9)))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 2 7 0x1a65b40f386)))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 3 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 2 7 0x1969140f386)))))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g1_ok :
    ∃ ts, checkModelList modelsShard2_c9_g1 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 0 9 0x125544c73cb246 (.failContra10 2 1 7 0x195d638c203)))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 4 1 (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 7 0xb2554d4486 (.failContra10 2 1 6 0x5d938a203)))))))),
    (.failExc10 2 0 9 0x125544c73cb246 (.failContra10 2 1 9 0x166585c838c285)),
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 1 7 0x185d638a243 (.failContra10 2 2 8 0x6d9691408344))))))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g2_ok :
    ∃ ts, checkModelList modelsShard2_c9_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 1 6 0x59838a243 (.failContra10 2 2 4 0x6da344)))))),
    (.triStar 3 0 (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 1 8 0x5d558938c283 (.failContra10 2 2 6 0x69b448344))))))),
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 1 6 0x59838a243 (.failContra10 2 2 6 0x41b699344)))))),
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.triStar 4 2 (.failExc10 2 1 6 0x5d538a243 (.failContra10 2 2 6 0x4196da344))))))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g3_ok :
    ∃ ts, checkModelList modelsShard2_c9_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 1 7 0x1655734c285 (.failContra10 2 2 9 0x1b65a39141c3c6)))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x155123cb1c6 (.failContra10 2 2 9 0x1c6d941121a344)))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 1 7 0x165d530d2c5 (.failContra10 2 2 8 0x6d968e4503c6))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 1 8 0x30b358597545 (.failContra10 2 2 7 0x196d13ce406)))))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g4_ok :
    ∃ ts, checkModelList modelsShard2_c9_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 1 6 0x2d85d6345 (.failContra10 2 2 4 0x6903c6)))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 1 7 0x1759830d2c5 (.failContra10 2 2 8 0x65b6913903c6))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 1 7 0x1559830d2c5 (.failContra10 2 2 8 0x6996ce4503c6))))),
    (.failExc10 2 0 9 0x1455349138c1c4 (.failContra10 2 1 9 0x1865758934b206))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g5_ok :
    ∃ ts, checkModelList modelsShard2_c9_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 1 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 1 7 0x185d528d2c5 (.failContra10 2 2 6 0x6da44f386)))))),
    (.triStar 6 0 (.triStar 4 0 (.triStar 3 1 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 1 6 0x2d55d6345 (.failContra10 2 2 7 0x1a65140f386))))))),
    (.triStar 4 0 (.triStar 3 1 (.triStar 5 0 (.triStar 3 0 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 1 8 0x28b358597545 (.failContra10 2 2 5 0x1939c446)))))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 1 7 0x1559828d2c5 (.failContra10 2 2 7 0x1b69940f386))))))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g6_ok :
    ∃ ts, checkModelList modelsShard2_c9_g6 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 3 1 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 1 7 0x1759828d2c5 (.failContra10 2 2 5 0x1a6d1386)))))),
    (.triStar 3 1 (.triStar 5 1 (.failExc10 2 1 9 0x1761654a34c2c5 (.failContra10 2 2 7 0x1a65140f386)))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 6 2 (.failExc10 2 1 8 0x5955cc28d2c5 (.failContra10 2 2 6 0x69b40f386))))))),
    (.triStar 5 1 (.triStar 3 0 (.failExc10 2 1 9 0x1561758a34c2c5 (.failContra10 2 2 7 0x1a6d93d0386))))
  ], by decide +kernel⟩

private theorem certsShard2_c9_g7_ok :
    ∃ ts, checkModelList modelsShard2_c9_g7 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 5 1 (.triStar 6 1 (.triStar 6 0 (.failExc10 2 1 6 0x617348143 (.failContra10 2 2 8 0x69970f2c9404)))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 6 0 (.failExc10 2 1 6 0x617348143 (.failContra10 2 2 8 0x69c64f2502c4)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c9` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c9_ok :
    ∃ ts, checkModelList modelsShard2_c9 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c9_g0_ok) certsShard2_c9_g1_ok) certsShard2_c9_g2_ok) certsShard2_c9_g3_ok) certsShard2_c9_g4_ok) certsShard2_c9_g5_ok) certsShard2_c9_g6_ok) certsShard2_c9_g7_ok

private theorem certsShard2_c10_g0_ok :
    ∃ ts, checkModelList modelsShard2_c10_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 1 (.triStar 6 0 (.failExc10 2 1 6 0x617348143 (.failContra10 2 2 7 0x1a6d03c92c4))))),
    (.triStar 4 0 (.triStar 3 0 (.failExc10 2 0 9 0x14553487289203 (.failContra10 2 2 7 0x196d140e3c6)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 0 9 0x15513487289203 (.failContra10 2 2 8 0x65a6d13903c6)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 0 9 0x125544c7289203 (.failContra10 2 2 7 0x1c69944f386))))
  ], by decide +kernel⟩

private theorem certsShard2_c10_g1_ok :
    ∃ ts, checkModelList modelsShard2_c10_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d23c7184 (.failContra10 2 2 8 0x69c651350243))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d23c7184 (.failContra10 2 2 7 0x1b65140d243))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d23c7184 (.failContra10 2 2 7 0x1b651349403))))),
    (.triStar 6 0 (.triStar 4 0 (.triStar 5 1 (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 8 0x5544911ce304 (.failContra10 2 2 7 0x196cf2ca403)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c10_g2_ok :
    ∃ ts, checkModelList modelsShard2_c10_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 0 (.failExc10 2 0 9 0x125544d138c1c4 (.failContra10 2 2 7 0x1c68f2ca403)))),
    (.triStar 4 0 (.triStar 6 1 (.failExc10 2 0 9 0x1455349138c1c4 (.failContra10 2 2 8 0x69970f2d0283)))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 6 0x55340d1c5 (.failContra10 2 1 9 0x1865758944b284))))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 6 0 (.triStar 3 2 (.triStar 6 2 (.failExc10 2 0 8 0x51348d40e1c5 (.failContra10 2 1 8 0x24a4595d8584)))))))
  ], by decide +kernel⟩

private theorem certsShard2_c10_g3_ok :
    ∃ ts, checkModelList modelsShard2_c10_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x1551340d1c5 (.failContra10 2 1 9 0x1865758944b284)))),
    (.triStar 5 0 (.triStar 6 1 (.triStar 3 0 (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 8 0x5154ca2091c3 (.failContra10 2 2 7 0x196d13ce406))))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 7 0x155122891c3 (.failContra10 2 2 9 0x1971a6ce4503c6)))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 9 0x125544ca2481c3 (.failContra10 2 2 8 0x71a64f391406)))))
  ], by decide +kernel⟩

private theorem certsShard2_c10_g4_ok :
    ∃ ts, checkModelList modelsShard2_c10_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 2 (.triStar 6 0 (.triStar 6 2 (.failExc10 2 1 8 0x29125a6585c4 (.failContra10 2 2 6 0x71b3c8185)))))),
    (.triStar 3 1 (.triStar 3 2 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 1 8 0x2d125a6585c4 (.failContra10 2 2 6 0x71b3c8185)))))),
    (.triStar 3 1 (.failExc10 2 1 9 0x1a6585d12ca244 (.failContra10 2 2 6 0x71b3c8185))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 4 2 (.failExc10 2 2 6 0x71a44f185 (.erase10 2 1 10 22 3 8 0x6555ce30b296 (.erase10 2 1 11 21 3 8 0x65654d30e28b (.erase10 2 1 13 21 0 8 0x5d654e34c2ca (.erase10 2 1 13 22 2 5 0x1558d2ca (.failExc10 3 1 8 0x59448d2c91c6 (.failContra10 3 2 9 0x1b65371044e204)))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c10_g5_ok :
    ∃ ts, checkModelList modelsShard2_c10_g5 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 4 1 (.triStar 3 2 (.triStar 4 0 (.triStar 3 0 (.triStar 5 2 (.triStar 6 2 (.triStar 2 0 (.triStar 4 2 (.failExc10 2 2 6 0x71a44f185 (.erase10 2 0 7 18 2 6 0x512247203 (.erase10 2 0 9 18 3 6 0x489207103 (.triStar 18 2 (.erase10 2 1 10 21 0 9 0x1665754d38c2ca (.erase10 2 1 10 21 2 7 0x1855738c28b (.erase10 2 1 10 22 0 8 0x6565cc2ce54a (.erase10 2 1 10 22 2 8 0x61654d30b38a (.erase10 2 1 10 23 2 6 0x58e5cc2ca (.erase10 2 1 10 24 0 7 0x1854d30b38a (.erase10 2 1 10 24 2 6 0x2d858e54a (.erase10 2 1 11 21 3 6 0x54d5cc2ca (.triStar 21 2 (.erase10 2 1 11 22 2 4 0x5952ca (.erase10 2 1 11 22 3 5 0x163952ca (.triStar 11 0 (.erase10 2 1 11 24 0 5 0x183952ca (.erase10 2 1 11 25 3 5 0x193952ca (.erase10 2 1 12 22 3 6 0x58e34c2ca (.triStar 22 2 (.erase10 2 1 12 24 3 5 0xd61630b (.erase10 2 1 13 21 3 6 0x54e34c2ca (.triStar 21 0 (.erase10 2 1 13 25 3 6 0x64e34c2ca (.erase10 2 1 14 24 3 4 0x60e30a (.triStar 24 0 (.erase10 2 1 14 25 3 4 0x64e34c (.triStar 14 2 (.failExc10 3 0 6 0x64f30a142 (.failContra10 3 1 6 0x4cd2c91c6))))))))))))))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 3 0 (.triStar 5 2 (.triStar 6 2 (.failExc10 2 1 8 0x30b399617595 (.failContra10 2 2 6 0x71a44f185))))))),
    (.triStar 5 2 (.triStar 6 2 (.failExc10 2 0 9 0x1551348a2481c3 (.failContra10 2 1 8 0x5d958d30e2c4)))),
    (.triStar 5 2 (.triStar 6 2 (.failExc10 2 0 9 0x1551348a2481c3 (.failContra10 2 1 8 0x5d958d30e2c4))))
  ], by decide +kernel⟩

private theorem certsShard2_c10_g6_ok :
    ∃ ts, checkModelList modelsShard2_c10_g6 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 2 (.failExc10 2 0 9 0x1551348a2481c3 (.failContra10 2 1 8 0x5d958d30e2c4)))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 3 1 (.triStar 4 1 (.triStar 4 2 (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.triStar 7 1 (.triStar 7 2 (.failExc10 2 1 9 0x1551348c2ca248 (.failContra10 2 2 9 0x1a6585d140f38d))))))))))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.failExc10 2 1 8 0x51348c20b24a (.failContra10 2 2 8 0x6195d140e3cd))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 4 2 (.triStar 6 2 (.failExc10 2 1 8 0x51348c2ca248 (.failContra10 2 2 7 0x185d93ce350)))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c10` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c10_ok :
    ∃ ts, checkModelList modelsShard2_c10 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c10_g0_ok) certsShard2_c10_g1_ok) certsShard2_c10_g2_ok) certsShard2_c10_g3_ok) certsShard2_c10_g4_ok) certsShard2_c10_g5_ok) certsShard2_c10_g6_ok

end ClassicalSchur.TriangleRamseyFour62
