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
# Mode-1 refutation certificates, shard 4, part 10 (chunks 30 to 31, 62 models, 376 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c30_g0_ok :
    ∃ ts, checkModelList modelsShard4_c30_g0 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 4 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 6 0x5d234c1c6 (.failContra10 2 2 6 0x4ce50f448)))))),
    (.triStar 5 0 (.triStar 7 2 (.triStar 8 0 (.triStar 4 2 (.triStar 8 1 (.triStar 7 0 (.failExc10 2 0 7 0x1a55740e246 (.failContra10 2 1 5 0x164912c3)))))))),
    (.triStar 8 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 6 0x5d234c1c5))))))),
    (.triStar 4 1 (.triStar 6 1 (.triStar 6 2 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x5d234c1c5 (.failContra10 2 2 7 0x194d03d1388)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g1_ok :
    ∃ ts, checkModelList modelsShard4_c30_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 8 0 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 7 0x1661124e307 (.failContra10 2 1 6 0x55334a183))))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x5d52c9103 (.failContra10 2 1 6 0x61434c1c5)))),
    (.triStar 5 1 (.triStar 8 2 (.failExc10 2 0 7 0x1655a40d246 (.failContra10 2 2 6 0x4ca64f207)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x5d42ca243 (.failContra10 2 1 6 0x60d1c6144)))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g2_ok :
    ∃ ts, checkModelList modelsShard4_c30_g2 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 5 1 (.triStar 7 0 (.triStar 5 2 (.triStar 4 0 (.triStar 8 2 (.failExc10 2 0 7 0x1559a350246 (.failContra10 2 1 5 0x174912c3)))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 7 0x185894523c5 (.failContra10 2 1 6 0x65540c183)))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 6 0x5c968a143 (.failContra10 2 2 7 0x164d04543c8)))))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x5d52ca103 (.failContra10 2 1 6 0x61434c1c6))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g3_ok :
    ∃ ts, checkModelList modelsShard4_c30_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 1 (.triStar 8 1 (.triStar 2 1 (.triStar 7 1 (.failExc10 3 0 7 0x1759238d24b (.failContra10 3 2 7 0x154cf290305))))))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 0 6 0x60968a143 (.failContra10 2 2 8 0x51754e4503c8))))),
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x6162ca103 (.failContra10 2 1 6 0x55234c1c5)))),
    (.triStar 3 1 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 1 6 0x55234c1c5 (.failContra10 2 2 7 0x1465140f388)))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g4_ok :
    ∃ ts, checkModelList modelsShard4_c30_g4 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 6 1 (.triStar 7 0 (.failExc10 2 1 6 0x55234c185 (.failContra10 2 2 7 0x1465140f388))))),
    (.triStar 8 1 (.triStar 2 2 (.triStar 6 0 (.triStar 6 2 (.failExc10 3 1 6 0x4d644c2c5 (.failContra10 3 2 6 0x6123cd102)))))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 8 1 (.triStar 3 1 (.triStar 6 0 (.triStar 7 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 1 6 0x50a207183 (.erase10 2 0 9 18 2 8 0x5d854d311252 (.erase10 2 0 9 21 3 7 0x1755244e309 (.triStar 9 2 (.erase10 2 0 9 23 3 7 0x1754d44e309 (.erase10 2 0 9 24 3 6 0x31748d609 (.erase10 2 0 12 18 2 5 0x1748e309 (.erase10 2 0 12 23 2 4 0x5d2309 (.erase10 2 0 12 23 3 5 0x12397309 (.erase10 2 0 12 24 3 6 0x61544d309 (.erase10 2 0 13 18 1 6 0x48e44d309 (.erase10 2 0 13 21 3 4 0x54d309 (.erase10 2 0 13 23 2 4 0x5d2349 (.erase10 2 0 13 23 3 4 0x5d534c (.triStar 23 1 (.erase10 2 0 14 18 1 4 0x48e349 (.erase10 2 0 14 21 3 6 0x55138d309 (.erase10 2 0 14 24 2 4 0x61238c (.erase10 2 0 14 24 3 4 0x61538c (.triStar 14 1 (.failExc10 3 0 6 0x5503891c6 (.failContra10 3 2 5 0x1850d284))))))))))))))))))))))))))))))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 6 1 (.failExc10 2 0 7 0x1754b30a243 (.failContra10 2 1 6 0x48d1c6144)))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g5_ok :
    ∃ ts, checkModelList modelsShard4_c30_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 2 (.triStar 6 0 (.failExc10 2 1 6 0x48b5d1103 (.failContra10 2 2 8 0x51364d3cc288))))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 1 6 0x61234c1c6 (.failContra10 2 2 7 0x19553391408)))))),
    (.triStar 4 2 (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 8 0x61548d24f308 (.failContra10 2 1 6 0x5d438a185))))),
    (.triStar 6 0 (.triStar 8 0 (.triStar 4 0 (.triStar 4 1 (.triStar 8 2 (.triStar 5 2 (.failExc10 2 0 7 0x1859238d247 (.failContra10 2 1 5 0x174d12c3))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g6_ok :
    ∃ ts, checkModelList modelsShard4_c30_g6 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 6 2 (.triStar 5 1 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 1 6 0x4d234c1c5 (.failContra10 2 2 7 0x146503d1388))))))),
    (.triStar 6 2 (.triStar 2 2 (.triStar 4 2 (.triStar 5 0 (.triStar 6 0 (.failExc10 3 0 6 0x61640e1c5 (.failContra10 3 1 9 0x155135cd30b291))))))),
    (.triStar 5 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 7 0x1859124e306 (.failContra10 2 1 6 0x54a207143))))),
    (.triStar 5 1 (.triStar 2 1 (.triStar 4 2 (.triStar 5 2 (.failExc10 3 0 6 0x61244f347 (.failContra10 3 1 6 0x69340c182))))))
  ], by decide +kernel⟩

private theorem certsShard4_c30_g7_ok :
    ∃ ts, checkModelList modelsShard4_c30_g7 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 6 2 (.triStar 7 0 (.failExc10 2 0 6 0x65240e1c5 (.failContra10 2 1 7 0x154d834c2c4))))),
    (.triStar 2 2 (.triStar 6 2 (.triStar 8 0 (.failExc10 3 0 6 0x61640e1c5 (.failContra10 3 1 6 0x51744d2c4)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c30` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c30_ok :
    ∃ ts, checkModelList modelsShard4_c30 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c30_g0_ok) certsShard4_c30_g1_ok) certsShard4_c30_g2_ok) certsShard4_c30_g3_ok) certsShard4_c30_g4_ok) certsShard4_c30_g5_ok) certsShard4_c30_g6_ok) certsShard4_c30_g7_ok

private theorem certsShard4_c31_g0_ok :
    ∃ ts, checkModelList modelsShard4_c31_g0 ts = true :=
  ⟨[
    (.triStar 6 2 (.failExc10 2 0 6 0x61640e1c5 (.failContra10 2 1 9 0x1a55349134c2c4))),
    (.triStar 7 1 (.triStar 5 1 (.triStar 3 2 (.triStar 6 1 (.failExc10 2 0 5 0x174913c4 (.failContra10 2 2 6 0x59438b203)))))),
    (.triStar 5 1 (.triStar 4 2 (.triStar 7 2 (.triStar 8 2 (.triStar 4 0 (.failExc10 2 0 5 0x185ca243 (.failContra10 2 1 6 0x49338d2c6))))))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 5 1 (.triStar 5 0 (.triStar 8 2 (.triStar 4 2 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 7 0x1755238d2c6))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g1_ok :
    ∃ ts, checkModelList modelsShard4_c31_g1 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 8 1 (.triStar 3 0 (.triStar 4 2 (.triStar 5 1 (.triStar 5 2 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 7 0x1955738d306)))))))),
    (.triStar 7 1 (.triStar 8 1 (.triStar 3 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 6 0x65738c185))))))),
    (.triStar 6 1 (.triStar 3 0 (.failExc10 2 0 6 0x5d52c9103 (.failContra10 2 2 6 0x65158f207)))),
    (.triStar 7 1 (.triStar 4 0 (.triStar 8 1 (.triStar 4 2 (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 5 0x1a64a243 (.failContra10 2 1 7 0x134982ce306))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g2_ok :
    ∃ ts, checkModelList modelsShard4_c31_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 8 2 (.failExc10 2 1 6 0x4d238d185 (.failContra10 2 2 6 0x5d444f207)))),
    (.triStar 3 2 (.triStar 4 0 (.triStar 8 2 (.triStar 7 2 (.failExc10 2 1 6 0x48d54e306 (.failContra10 2 2 6 0x59344f207)))))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 1 6 0x61238d185 (.failContra10 2 2 6 0x65154f207)))),
    (.triStar 5 1 (.triStar 3 0 (.failExc10 2 0 6 0x5d52c9103 (.failContra10 2 2 6 0x65158f207))))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g3_ok :
    ∃ ts, checkModelList modelsShard4_c31_g3 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 7 1 (.triStar 4 2 (.triStar 3 1 (.triStar 4 0 (.triStar 5 1 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 2 5 0x144d13c7)))))))),
    (.triStar 6 0 (.triStar 5 1 (.triStar 7 1 (.triStar 6 2 (.failExc10 2 0 6 0x5d42ca243 (.failContra10 2 1 6 0x61238d144)))))),
    (.triStar 4 0 (.failExc10 2 1 6 0x48d54e185 (.failContra10 2 2 6 0x59344f207))),
    (.triStar 3 2 (.triStar 5 0 (.triStar 8 1 (.failExc10 2 1 6 0x50b60d206 (.failContra10 2 2 8 0x4da49044e284)))))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g4_ok :
    ∃ ts, checkModelList modelsShard4_c31_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 1 6 0x61238d185 (.failContra10 2 2 6 0x50f551207))),
    (.triStar 4 0 (.failExc10 2 0 9 0x1a5d54cc2ca243 (.failContra10 2 1 6 0x61638d185))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 5 0 (.triStar 7 0 (.failExc10 2 0 6 0x6153c91c4 (.failContra10 2 2 7 0x145932d1403)))))),
    (.triStar 2 1 (.triStar 5 1 (.triStar 5 2 (.triStar 8 2 (.triStar 4 2 (.triStar 7 2 (.failExc10 3 0 9 0x1561648e44f349 (.failContra10 3 1 6 0x69340c182))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g5_ok :
    ∃ ts, checkModelList modelsShard4_c31_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x1a4894563c4 (.failContra10 2 2 6 0x64b50a207)))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 0 7 0x1754b30a243 (.failContra10 2 1 6 0x4d238d185)))))),
    (.triStar 5 0 (.triStar 3 0 (.triStar 4 0 (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x59230a248 (.failContra10 2 2 6 0x5d544f38d))))))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x58c2481c6))))))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g6_ok :
    ∃ ts, checkModelList modelsShard4_c31_g6 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 2 (.triStar 7 2 (.triStar 4 1 (.failExc10 3 0 6 0x5d634b282 (.failContra10 3 1 6 0x48c54e207)))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 9 0 (.failExc10 2 0 6 0x5ca185103 (.failContra10 2 1 5 0x1848c2c7)))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 9 0 (.failExc10 2 0 6 0x64a185103 (.failContra10 2 1 5 0x1748c2c7)))))),
    (.triStar 7 2 (.failExc10 2 0 6 0x5ca185103 (.failContra10 2 1 6 0x48c60b248)))
  ], by decide +kernel⟩

private theorem certsShard4_c31_g7_ok :
    ∃ ts, checkModelList modelsShard4_c31_g7 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 8 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 0 8 0x55648a3cd2c7 (.failContra10 2 1 5 0x174ce303))))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5ca64b143 (.failContra10 2 1 6 0x54c2481c6))),
    (.triStar 8 1 (.triStar 4 1 (.failExc10 2 0 7 0x1548f30a347 (.failContra10 2 1 6 0x60e206143)))),
    (.triStar 4 2 (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 5 0x195cb283 (.failContra10 2 1 6 0x48c2481c6))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c31` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c31_ok :
    ∃ ts, checkModelList modelsShard4_c31 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c31_g0_ok) certsShard4_c31_g1_ok) certsShard4_c31_g2_ok) certsShard4_c31_g3_ok) certsShard4_c31_g4_ok) certsShard4_c31_g5_ok) certsShard4_c31_g6_ok) certsShard4_c31_g7_ok

end ClassicalSchur.TriangleRamseyFour62
