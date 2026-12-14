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
# Mode-1 refutation certificates, shard 2, part 1 (chunks 2 to 3, 57 models, 400 `HTree` nodes)

Each theorem `certsShard2_cK_ok` checks the models of `modelsShard2_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard2_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard2_c2_g0_ok :
    ∃ ts, checkModelList modelsShard2_c2_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 1 6 0x5d52ca185 (.erase10 2 2 13 25 0 10 0x6da65c61140e34f (.failExc10 3 0 7 0x185d538b282 (.failContra10 3 1 7 0x1465220d1c6)))))))),
    (.triStar 3 1 (.triStar 6 0 (.failExc10 2 0 9 0x1349550a1cf346 (.failContra10 2 2 7 0x1b69944c204)))),
    (.triStar 2 0 (.failExc10 3 0 9 0x1261470740e306 (.failContra10 3 1 6 0x55344a144))),
    (.triStar 3 0 (.triStar 5 2 (.triStar 5 1 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x5d52ca185 (.erase10 2 2 14 27 1 9 0x1c69844f35b40e (.erase10 2 2 15 28 0 9 0x197186d140f34e (.erase10 2 2 16 24 1 8 0x65c6cd3ce610 (.erase10 2 2 17 26 1 9 0x1c69961044f34e (.failExc10 3 0 7 0x1a55744b282 (.failContra10 3 1 9 0x1649950c1cd206))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c2_g1_ok :
    ∃ ts, checkModelList modelsShard2_c2_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.triStar 3 2 (.failExc10 2 0 7 0x155133cd286 (.failContra10 2 1 6 0x5d638b144))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 3 1 (.triStar 3 2 (.failExc10 2 0 7 0x134873cd286 (.failContra10 2 1 6 0x5d638b144)))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 5 1 (.triStar 3 1 (.triStar 3 2 (.failExc10 2 0 6 0x55328f346 (.failContra10 2 1 6 0x5d638b144))))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 2 1 (.triStar 6 0 (.failExc10 3 0 7 0x156ce307406 (.failContra10 3 2 8 0x61364f34b204))))))
  ], by decide +kernel⟩

private theorem certsShard2_c2_g2_ok :
    ∃ ts, checkModelList modelsShard2_c2_g2 ts = true :=
  ⟨[
    (.triStar 2 1 (.triStar 6 0 (.failExc10 3 0 9 0x1261470740e306 (.failContra10 3 2 7 0x166572cd204)))),
    (.triStar 5 1 (.triStar 2 1 (.triStar 6 0 (.failExc10 3 0 7 0x1c60e1cc406 (.failContra10 3 2 6 0x357656204))))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 4 0 (.failExc10 2 1 7 0x1a617349206 (.failContra10 2 2 6 0x71b40f103))))),
    (.triStar 3 2 (.triStar 4 0 (.failExc10 2 0 9 0x144954d11ce2c4 (.failContra10 2 1 8 0x5d958d309206))))
  ], by decide +kernel⟩

private theorem certsShard2_c2_g3_ok :
    ∃ ts, checkModelList modelsShard2_c2_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 9 0x154942d11d3384 (.failContra10 2 1 9 0x1665760834c246)),
    (.triStar 4 2 (.triStar 6 1 (.failExc10 3 0 7 0x166152cd282 (.failContra10 3 1 6 0x652387185)))),
    (.triStar 4 2 (.triStar 6 0 (.triStar 6 2 (.triStar 2 0 (.triStar 3 2 (.triStar 5 2 (.failExc10 3 2 6 0x7133c9144 (.erase10 3 1 7 22 2 9 0x1951258d2cc207 (.erase10 3 1 8 23 3 9 0x145d258d2cc1c8 (.erase10 3 1 11 20 3 9 0x1749650d30b207 (.erase10 3 1 11 23 2 9 0x195d458d1cc20b (.failExc10 4 1 7 0x175132c9206 (.failContra10 4 2 9 0x1865548e34a1c3))))))))))))),
    (.triStar 5 0 (.failExc10 2 1 6 0x617389183 (.failContra10 2 2 9 0x1c65b690211304)))
  ], by decide +kernel⟩

private theorem certsShard2_c2_g4_ok :
    ∃ ts, checkModelList modelsShard2_c2_g4 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 2 (.triStar 2 0 (.triStar 6 2 (.failExc10 3 0 8 0x30b616550682 (.failContra10 3 2 8 0x6d44cd2473c6)))))),
    (.triStar 4 1 (.triStar 2 0 (.failExc10 3 0 9 0x195976ce2d0302 (.failContra10 3 2 7 0x185123491c6)))),
    (.triStar 5 1 (.triStar 4 1 (.triStar 2 0 (.failExc10 3 0 7 0xb5d541c682 (.failContra10 3 2 6 0x4cd3c91c6))))),
    (.triStar 2 2 (.failExc10 4 0 6 0x6d940d185 (.failContra10 4 2 9 0x186945ce44b203)))
  ], by decide +kernel⟩

private theorem certsShard2_c2_g5_ok :
    ∃ ts, checkModelList modelsShard2_c2_g5 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 4 2 (.triStar 6 2 (.triStar 3 2 (.triStar 5 2 (.failExc10 2 1 6 0x5ce185103 (.erase10 2 0 7 18 2 10 0x59355448f34b287 (.erase10 2 0 7 19 1 8 0x51548d3ca4c7 (.erase10 2 0 7 19 2 8 0x5944cf34b287 (.erase10 2 0 7 20 2 7 0x124d42cd287 (.erase10 2 0 10 18 1 8 0x34f5154d2287 (.erase10 2 0 10 18 2 7 0x135122cd287 (.erase10 2 0 10 20 2 4 0x50d287 (.erase10 2 0 10 20 3 5 0x144d2287 (.erase10 2 0 11 18 1 6 0x4cd48b287 (.erase10 2 0 11 18 2 6 0x48f34b287 (.erase10 2 0 11 19 2 5 0x1348b287 (.erase10 2 0 11 19 3 5 0x1348b287 (.triStar 11 1 (.erase10 2 0 11 20 3 6 0x50f34b287 (.erase10 2 0 13 18 2 6 0x48f34b287 (.erase10 2 0 15 18 2 4 0x48f34b (.erase10 2 0 15 20 1 4 0x5123ca (.erase10 2 0 15 20 3 4 0x50f2c7 (.triStar 15 2 (.failExc10 3 0 6 0x4d138a1c6 (.failContra10 3 1 5 0x85942c2))))))))))))))))))))))))))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.failExc10 2 0 9 0x1551348a1cf2cd (.failContra10 2 1 6 0x5ce185103))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 8 0x59348d2872cf (.failContra10 2 1 6 0x5ce185103)))))))),
    (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.failExc10 2 0 8 0x51348f2ca1cd (.failContra10 2 1 6 0x5ce185103))))))
  ], by decide +kernel⟩

private theorem certsShard2_c2_g6_ok :
    ∃ ts, checkModelList modelsShard2_c2_g6 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 3 1 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 0 (.triStar 6 2 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 1 6 0x5ce185103 (.erase10 2 0 7 18 2 8 0x51348f34b287 (.erase10 2 0 7 19 1 8 0x5954cb28f347 (.erase10 2 0 10 18 2 5 0x13352287 (.erase10 2 2 8 24 0 8 0x65b68c250218 (.erase10 2 2 8 25 0 8 0x6da65844c248 (.erase10 2 2 8 26 3 8 0x25031c65a608 (.erase10 2 2 8 27 3 5 0x96986c8 (.erase10 2 2 8 28 1 6 0x31c650608 (.erase10 2 2 8 28 3 7 0x1c60c251408 (.triStar 28 0 (.erase10 2 2 9 25 1 5 0xc6d9248 (.erase10 2 2 9 25 3 6 0x690649608 (.triStar 9 0 (.failExc10 3 0 6 0x49138a1c6 (.failContra10 3 1 5 0x13308642))))))))))))))))))))))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 6 0 (.triStar 5 2 (.triStar 6 1 (.triStar 2 0 (.triStar 5 1 (.triStar 4 0 (.failExc10 2 2 9 0x186dc6913ce350 (.erase10 2 1 10 23 0 7 0x155cc2ca185 (.failExc10 3 0 7 0x1855038c2c2 (.failContra10 3 1 7 0xa2545d2205)))))))))))),
    (.failExc10 3 0 9 0x196d758e40c2c2 (.failContra10 3 1 9 0x1c5154d124a205))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c2` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c2_ok :
    ∃ ts, checkModelList modelsShard2_c2 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c2_g0_ok) certsShard2_c2_g1_ok) certsShard2_c2_g2_ok) certsShard2_c2_g3_ok) certsShard2_c2_g4_ok) certsShard2_c2_g5_ok) certsShard2_c2_g6_ok

private theorem certsShard2_c3_g0_ok :
    ∃ ts, checkModelList modelsShard2_c3_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 0 (.triStar 5 2 (.triStar 2 0 (.failExc10 3 0 7 0x1c5d038c2c2 (.failContra10 3 1 7 0x112566d3205)))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 6 1 (.triStar 5 1 (.failExc10 2 1 6 0x617388185 (.failContra10 2 2 7 0x1a651309403)))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 5 0 (.failExc10 2 1 6 0x617388185 (.failContra10 2 2 7 0x1c69940c243))))),
    (.triStar 4 2 (.triStar 4 1 (.triStar 6 1 (.triStar 5 0 (.failExc10 2 1 6 0x5c860e185 (.failContra10 2 2 5 0x116da243))))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g1_ok :
    ∃ ts, checkModelList modelsShard2_c3_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 4 1 (.triStar 5 0 (.triStar 5 1 (.failExc10 2 1 6 0x617388185 (.failContra10 2 2 6 0x69b40c243)))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 8 0x4d250e287446 (.failContra10 2 1 6 0x61934c2c3))))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 6 0 (.triStar 3 1 (.failExc10 2 0 8 0x55348e287446 (.failContra10 2 1 8 0x20d2d9617583)))))),
    (.triStar 4 2 (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 8 0x49454e287446 (.failContra10 2 1 7 0x195d834c2c3))))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g2_ok :
    ∃ ts, checkModelList modelsShard2_c3_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 9 0x1251354e1d1286 (.failContra10 2 2 6 0x71b40f103))),
    (.triStar 2 0 (.triStar 4 1 (.triStar 6 1 (.failExc10 3 0 7 0x126cc1d13c5 (.failContra10 3 1 6 0x59440b184))))),
    (.triStar 2 0 (.triStar 4 1 (.triStar 6 1 (.failExc10 3 0 8 0x59754f1d1305 (.failContra10 3 1 6 0x51240b184))))),
    (.triStar 2 0 (.triStar 4 1 (.triStar 6 1 (.triStar 2 1 (.failExc10 3 0 7 0x1260f1d1305 (.failContra10 3 1 6 0x55340b184))))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g3_ok :
    ∃ ts, checkModelList modelsShard2_c3_g3 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 1 (.triStar 6 1 (.failExc10 2 0 8 0x4944c81ca243 (.failContra10 2 1 6 0x5d630b144))))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 7 0x155122891c3 (.failContra10 2 1 6 0x5d630b144))))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 4 2 (.triStar 4 1 (.failExc10 2 0 7 0x134882891c3 (.failContra10 2 1 6 0x5d630b144)))))),
    (.triStar 6 0 (.triStar 6 1 (.triStar 4 2 (.triStar 4 1 (.failExc10 2 0 8 0x4d5507289203 (.failContra10 2 1 6 0x5d630b144))))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g4_ok :
    ∃ ts, checkModelList modelsShard2_c3_g4 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 7 0x125131cf344 (.failContra10 2 2 9 0x1b65c691310243)))),
    (.triStar 4 1 (.triStar 6 0 (.triStar 5 2 (.triStar 4 0 (.failExc10 2 1 7 0x185d534c203 (.failContra10 2 2 7 0x1c65b40f285)))))),
    (.triStar 6 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x247495503 (.failContra10 2 1 6 0x5d630b144))))))),
    (.triStar 6 0 (.triStar 4 1 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x2535521c3 (.failContra10 2 1 6 0x5d630b144))))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g5_ok :
    ∃ ts, checkModelList modelsShard2_c3_g5 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 7 0x135122091c3 (.failContra10 2 1 6 0x5d630b144))))),
    (.triStar 3 2 (.failExc10 2 0 9 0x125535073cd2c4 (.failContra10 2 1 6 0x616388185))),
    (.triStar 6 0 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 2 (.triStar 6 1 (.triStar 6 2 (.failExc10 2 2 6 0x6da3ca143 (.erase10 2 1 8 22 0 9 0x1755858d24c2c8 (.erase10 2 1 8 23 0 9 0x195d660d24c2c8 (.erase10 2 1 9 21 0 8 0x65854d2cc248 (.erase10 2 1 9 22 2 7 0x1558d30b248 (.erase10 2 1 9 22 3 8 0x5d55892cc608 (.erase10 2 1 9 24 0 5 0x85d6609 (.erase10 2 1 11 21 0 5 0x182552d6 (.erase10 2 1 11 23 2 5 0x855758b (.erase10 2 1 11 23 3 5 0x855758b (.failExc10 3 0 8 0x49850f1d1305 (.failContra10 3 1 5 0x1758b246))))))))))))))))))),
    (.triStar 2 1 (.triStar 6 0 (.triStar 2 2 (.triStar 3 2 (.triStar 4 0 (.triStar 4 2 (.triStar 5 2 (.failExc10 2 2 6 0x6da3ca143 (.erase10 2 1 8 21 3 9 0x1655960d24b20c (.triStar 8 0 (.erase10 2 1 8 23 3 7 0x1761534c2c8 (.erase10 2 1 8 24 0 6 0x60d24c2c8 (.erase10 2 1 9 21 3 7 0x1854d30b248 (.erase10 2 1 9 22 3 7 0x1655834c24b (.erase10 2 1 9 23 0 6 0x60b5495c8 (.erase10 2 1 11 21 3 7 0x1754d30b248 (.triStar 21 2 (.failExc10 3 0 7 0xc3d46d8485 (.failContra10 3 1 7 0x1629740b246)))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g6_ok :
    ∃ ts, checkModelList modelsShard2_c3_g6 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.triStar 3 1 (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 9 0x72ce413496554 (.failContra10 2 1 6 0x5d1609103)))))))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x6115c9103 (.failContra10 2 2 6 0x6cd3ca206)))))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 4 0 (.failExc10 2 1 6 0x617449103 (.failContra10 2 2 7 0x1b65a3ca206))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 1 6 0x5d1609103 (.failContra10 2 2 7 0x1c64d2883c6)))))
  ], by decide +kernel⟩

private theorem certsShard2_c3_g7_ok :
    ∃ ts, checkModelList modelsShard2_c3_g7 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 5 2 (.triStar 4 1 (.triStar 6 0 (.failExc10 3 1 7 0x1a61b3cc284 (.failContra10 3 2 8 0x5d44cb251382)))))),
    (.triStar 5 1 (.triStar 3 2 (.triStar 4 0 (.triStar 5 0 (.triStar 5 2 (.triStar 6 0 (.failExc10 2 0 6 0x51344e184 (.erase10 2 1 8 21 3 9 0x185d558d24830b (.erase10 2 1 8 22 2 5 0x153562c8 (.erase10 2 1 9 22 0 6 0x58d30b248 (.failExc10 3 1 7 0x1c54f30a204 (.failContra10 3 2 7 0x144ce2c9582))))))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard2_c3` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard2_c3_ok :
    ∃ ts, checkModelList modelsShard2_c3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard2_c3_g0_ok) certsShard2_c3_g1_ok) certsShard2_c3_g2_ok) certsShard2_c3_g3_ok) certsShard2_c3_g4_ok) certsShard2_c3_g5_ok) certsShard2_c3_g6_ok) certsShard2_c3_g7_ok

end ClassicalSchur.TriangleRamseyFour62
