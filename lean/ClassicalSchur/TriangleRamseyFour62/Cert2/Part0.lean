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
# Mode-1 refutation certificates, shard 2, part 0 (chunks 0 to 1, 62 models, 391 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c0_g0_ok :
    ∃ ts, checkModelList modelsShard2_c0_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 5 1 (.failExc10 4 1 9 0x1c4954cf1cc245 (.failContra10 4 2 7 0x185d438a203)))),
    (.triStar 5 2 (.triStar 4 1 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.triStar 6 2 (.triStar 4 0 (.triStar 6 0 (.triStar 2 1 (.triStar 5 1 (.failExc10 3 1 8 0x5164cc1cd288 (.erase10 3 2 9 24 3 4 0x612246 (.erase10 3 2 15 24 0 6 0x60940f184 (.failExc10 2 2 9 0x1a7186d140f38d (.erase10 2 1 10 21 0 6 0x5952ca5c5 (.erase10 2 1 10 21 2 7 0x1654c2ca185 (.erase10 2 1 11 21 3 4 0x54b285 (.triStar 11 0 (.failExc10 4 1 8 0x51a54f1cc245 (.failContra10 4 2 6 0x4d138a203))))))))))))))))))))),
    (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.triStar 6 2 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 5 1 (.failExc10 2 2 9 0x1171961035b39a (.erase10 2 1 10 21 3 4 0x54b285 (.failExc10 3 1 8 0x51354a1cd308 (.erase10 3 2 15 18 0 7 0x194903c9184 (.failExc10 4 1 7 0x1448c1cf245 (.failContra10 4 2 8 0x5d36d1388283))))))))))))))),
    (.triStar 4 1 (.triStar 6 0 (.triStar 3 2 (.failExc10 2 0 7 0x125131cf345 (.failContra10 2 2 7 0x1c69940c243)))))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g1_ok :
    ∃ ts, checkModelList modelsShard2_c0_g1 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 8 0x4d250d2873c5 (.failContra10 2 2 8 0x40971b64c683)))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 6 0 (.triStar 3 2 (.failExc10 2 0 7 0x73544d23c5 (.failContra10 2 2 6 0x69b40c243)))))),
    (.triStar 5 2 (.triStar 6 2 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x144c7392445 (.failContra10 2 1 7 0x185ca20d303)))))),
    (.triStar 6 2 (.triStar 4 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 7 0x125131d1385 (.failContra10 2 1 7 0x1961634c203))))))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g2_ok :
    ∃ ts, checkModelList modelsShard2_c0_g2 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 6 2 (.triStar 4 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 7 0x15507393445 (.failContra10 2 1 6 0x29758c643))))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 7 0x1354d2873c5 (.failContra10 2 2 7 0x1a65b250303)))))),
    (.triStar 6 2 (.triStar 3 1 (.triStar 6 1 (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 7 0x124cd1ca3c5 (.failContra10 2 2 8 0x6d9449710303))))))),
    (.triStar 5 0 (.triStar 4 1 (.failExc10 2 0 9 0x125535073cd285 (.failContra10 2 2 7 0x1969c250303))))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g3_ok :
    ∃ ts, checkModelList modelsShard2_c0_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 0 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 8 0x55348a1cf345 (.failContra10 2 2 6 0x31b699403))))))),
    (.triStar 6 1 (.triStar 4 2 (.triStar 6 2 (.triStar 3 2 (.failExc10 2 0 7 0x113954d2505 (.failContra10 2 2 6 0x71b40f103)))))),
    (.triStar 6 1 (.failExc10 2 0 9 0x125154d11ce2c5 (.failContra10 2 2 6 0x71b40f103))),
    (.triStar 4 2 (.triStar 6 2 (.triStar 3 0 (.triStar 5 2 (.triStar 3 2 (.triStar 5 0 (.failExc10 2 0 9 0x144954d11ce2c5 (.failContra10 2 1 7 0x1959824d28c))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g4_ok :
    ∃ ts, checkModelList modelsShard2_c0_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 2 (.triStar 3 2 (.failExc10 2 0 7 0x1351244b385 (.failContra10 2 1 9 0x1765660d24c288))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 2 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1759430b246))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 5 0 (.triStar 3 2 (.failExc10 2 0 6 0x4c8487143 (.failContra10 2 1 6 0x58b50c246)))))),
    (.triStar 5 0 (.triStar 5 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 7 0x1551730a246)))))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g5_ok :
    ∃ ts, checkModelList modelsShard2_c0_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 5 1 (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4874c8103 (.failContra10 2 1 6 0x54b30a246)))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 6 0x4c7488103 (.failContra10 2 1 5 0x14257306)))))),
    (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4c7488103 (.failContra10 2 1 7 0x155cc2ca246))))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 9 0x155945ca30b246)))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g6_ok :
    ∃ ts, checkModelList modelsShard2_c0_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x1655430b246)))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 7 0x155cb28c246))))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 0 7 0x125151cf346 (.failContra10 2 1 7 0x1761620b283))))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 9 0x1759550c2ca246)))
  ], by decide +kernel⟩

private theorem certsShard2_c0_g7_ok :
    ∃ ts, checkModelList modelsShard2_c0_g7 ts = true :=
  ⟨[
    (.triStar 4 1 (.failExc10 2 0 6 0x4d2207143 (.failContra10 2 1 9 0x155d650a30b246))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 7 0x1655430b246))))),
    (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x125151cf346 (.failContra10 2 2 9 0x1c69b650211304)))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 4 2 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 0 7 0x154d21cf346 (.failContra10 2 2 7 0x1a6d9211304)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c0` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c0_ok :
    ∃ ts, checkModelList modelsShard2_c0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c0_g0_ok) certsShard2_c0_g1_ok) certsShard2_c0_g2_ok) certsShard2_c0_g3_ok) certsShard2_c0_g4_ok) certsShard2_c0_g5_ok) certsShard2_c0_g6_ok) certsShard2_c0_g7_ok

private theorem certsShard2_c1_g0_ok :
    ∃ ts, checkModelList modelsShard2_c1_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 6 0x4873cd246 (.failContra10 2 2 7 0x869931c6c4))))),
    (.triStar 6 1 (.triStar 3 2 (.triStar 5 1 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 6 0x3535543c6 (.failContra10 2 2 7 0x831c6d9684))))))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d2207103 (.failContra10 2 1 9 0x165545cb28c246))),
    (.triStar 3 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2207144 (.failContra10 2 1 8 0x59550b28c246)))))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g1_ok :
    ∃ ts, checkModelList modelsShard2_c1_g1 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 3 2 (.triStar 5 1 (.triStar 6 0 (.failExc10 2 0 7 0x155133cd246 (.failContra10 2 2 7 0x1b69944c204)))))),
    (.triStar 3 1 (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 7 0x134873cd246 (.failContra10 2 2 7 0xc21b699704))))),
    (.triStar 3 2 (.triStar 5 1 (.failExc10 2 0 8 0x49454d2473c6 (.failContra10 2 1 9 0x185995ca20e2c5)))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 2 2 (.triStar 6 0 (.triStar 4 1 (.triStar 5 2 (.failExc10 3 0 7 0x1039a5d6546 (.failContra10 3 2 6 0x7183cb205))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g2_ok :
    ∃ ts, checkModelList modelsShard2_c1_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 2 1 (.failExc10 3 0 9 0x1271850740e306 (.failContra10 3 2 7 0x195d634b205)))),
    (.triStar 2 2 (.failExc10 3 0 6 0x6983cd185 (.failContra10 3 2 9 0x1b7174d044c204))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 6 0 (.triStar 5 1 (.triStar 2 0 (.triStar 4 1 (.triStar 3 1 (.triStar 6 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 3 1 6 0x552307184 (.failExc10 4 1 6 0x69744a143 (.erase10 4 2 7 19 1 8 0x6562cd4894c7 (.erase10 4 2 9 18 1 8 0x6562cd4d2247 (.failExc10 2 0 5 0x134891c3 (.erase10 2 2 13 24 0 9 0x1b65a6103d134e (.erase10 2 2 13 25 0 10 0x71b69940f44e358 (.erase10 2 2 13 26 1 7 0x1139b65a358 (.erase10 2 2 13 26 3 7 0x1139b65a358 (.erase10 2 2 13 28 1 7 0x1139c65a60d (.erase10 2 2 13 28 3 4 0x71a60d (.erase10 2 2 14 25 0 6 0x41b71938d (.erase10 2 2 14 26 1 5 0x1a65838d (.erase10 2 2 15 24 0 6 0x65160f38d (.erase10 2 2 16 24 1 6 0x61140f38d (.erase10 2 2 17 24 1 4 0x61140d (.failContra10 3 0 5 0x1a611382))))))))))))))))))))))))))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 6 0 (.triStar 2 1 (.triStar 2 0 (.triStar 4 1 (.triStar 3 1 (.triStar 6 1 (.failExc10 3 1 6 0x715307184 (.erase10 3 2 8 22 0 8 0x409614592288 (.erase10 3 2 9 18 1 6 0x59424a212 (.erase10 3 2 9 20 3 7 0x144903ca248 (.erase10 3 2 10 20 0 5 0x16512289 (.erase10 3 2 15 20 3 7 0x165103ca209 (.triStar 15 0 (.failExc10 4 1 6 0x5d244a143 (.failContra10 4 2 7 0x1551334b247)))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g3_ok :
    ∃ ts, checkModelList modelsShard2_c1_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 0 (.failExc10 2 0 6 0x5133cd185 (.failContra10 2 1 7 0x165d524b283)))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 2 1 (.failExc10 3 0 6 0x6983cd185 (.failContra10 3 2 7 0x174db40c204))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 6 0 (.triStar 2 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 3 0 6 0x6d93cd185 (.failContra10 3 1 9 0x1455c4ce2892c7)))))))),
    (.triStar 2 2 (.triStar 5 0 (.triStar 6 0 (.failExc10 3 0 6 0x71a3cd185 (.failContra10 3 2 7 0x1955140c204)))))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g4_ok :
    ∃ ts, checkModelList modelsShard2_c1_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 2 1 (.triStar 4 2 (.failExc10 3 1 8 0x51948d3081c6 (.failContra10 3 2 7 0x174db40a244))))),
    (.triStar 6 0 (.triStar 5 0 (.triStar 2 1 (.triStar 2 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 3 1 7 0x1c48d3131c6 (.failContra10 3 2 7 0x1a5d43ca244)))))))),
    (.triStar 4 1 (.triStar 4 0 (.triStar 5 0 (.triStar 5 1 (.triStar 6 2 (.triStar 2 1 (.triStar 2 0 (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 2 9 0x1b69865140d3ce (.erase10 2 0 8 19 2 5 0x144c9203 (.failExc10 3 1 7 0x1c4cd3081c6 (.failContra10 3 2 6 0x59240a244)))))))))))))),
    (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.failExc10 2 1 7 0x1655724b283 (.failContra10 2 2 7 0x1b69944c204)))))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g5_ok :
    ∃ ts, checkModelList modelsShard2_c1_g5 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 5 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 6 0x2d6617283 (.failContra10 2 2 5 0x1941c204)))))),
    (.triStar 6 0 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 7 0xb5d6295603 (.failContra10 2 2 6 0x65b40c204))))),
    (.triStar 3 2 (.triStar 5 1 (.triStar 5 0 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 0 6 0x5133cd185 (.erase10 2 1 8 22 0 9 0x1865558a24e2c8 (.erase10 2 1 9 23 0 9 0x1865758a20e24b (.failExc10 3 0 9 0x1a49c64c1d0386 (.failContra10 3 2 7 0x175133cd242)))))))))),
    (.triStar 5 0 (.failExc10 2 0 9 0x125544c744e2c5 (.failContra10 2 1 6 0x5d6308183)))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g6_ok :
    ∃ ts, checkModelList modelsShard2_c1_g6 ts = true :=
  ⟨[
    (.failExc10 3 1 9 0x1265454734c206 (.failContra10 3 2 9 0x1c6d74d03ca244)),
    (.triStar 5 0 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0x125131d1385 (.failContra10 2 1 6 0x5d6308183))))),
    (.triStar 4 0 (.triStar 3 2 (.failExc10 2 0 9 0x125154d11ce2c5 (.failContra10 2 1 7 0x195d6349206)))),
    (.triStar 3 2 (.triStar 3 1 (.triStar 4 2 (.failExc10 2 0 7 0xb395513485 (.failContra10 2 1 7 0x185cd309206)))))
  ], by decide +kernel⟩

private theorem certsShard2_c1_g7_ok :
    ∃ ts, checkModelList modelsShard2_c1_g7 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 2 0 (.failExc10 3 1 7 0x165122c91c5 (.failContra10 3 2 9 0x1b7174d140c204)))),
    (.triStar 2 0 (.triStar 2 1 (.triStar 6 0 (.failExc10 3 1 7 0x144c938b1c5 (.failContra10 3 2 7 0xc218655484)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c1` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c1_ok :
    ∃ ts, checkModelList modelsShard2_c1 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c1_g0_ok) certsShard2_c1_g1_ok) certsShard2_c1_g2_ok) certsShard2_c1_g3_ok) certsShard2_c1_g4_ok) certsShard2_c1_g5_ok) certsShard2_c1_g6_ok) certsShard2_c1_g7_ok

end ClassicalSchur.TriangleRamseyFour62
