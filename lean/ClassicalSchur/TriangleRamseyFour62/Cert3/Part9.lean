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
# Mode-1 refutation certificates, shard 3, part 9 (chunks 22 to 23, 64 models, 329 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c22_g0_ok :
    ∃ ts, checkModelList modelsShard3_c22_g0 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x51344e1c5 (.failContra10 2 1 7 0x176162cd308))))),
    (.triStar 4 2 (.triStar 3 1 (.triStar 5 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 9 0x1651348d40e309 (.failContra10 2 1 6 0x61744b143))))))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 1 6 0x59534c1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x59534c1c6))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g1_ok :
    ∃ ts, checkModelList modelsShard3_c22_g1 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 6 1 (.triStar 8 0 (.triStar 8 2 (.failExc10 2 1 6 0x5d538a1c3 (.erase10 2 0 11 18 1 7 0x1448f2c9206 (.failExc10 3 0 6 0x5d22ce247 (.failContra10 3 1 6 0x60d206102)))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.triStar 7 1 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x59434c1c6))))))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 1 6 0x59534c1c6)))),
    (.triStar 7 2 (.triStar 8 1 (.triStar 2 0 (.failExc10 3 0 7 0x1a49740e246 (.failContra10 3 1 7 0x194d644c2c4)))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g2_ok :
    ∃ ts, checkModelList modelsShard3_c22_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 8 0 (.triStar 8 2 (.failExc10 2 0 7 0x1349438b247 (.failContra10 2 1 6 0x5d634a183))))),
    (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x59534c1c6 (.failContra10 2 2 7 0x1a61744f388)))),
    (.triStar 4 0 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 1 6 0x54c58d1c6 (.failContra10 2 2 8 0x61765044f388))))),
    (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x59534c1c6 (.failContra10 2 2 7 0x1a61744f388))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g3_ok :
    ∃ ts, checkModelList modelsShard3_c22_g3 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 6 0x59438b1c3)))),
    (.triStar 5 0 (.triStar 6 1 (.triStar 3 0 (.failExc10 2 1 6 0x59534c1c6 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 3 1 (.triStar 4 0 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 6 0x59534c1c6 (.failContra10 2 2 6 0x5ce64f448)))))),
    (.triStar 3 0 (.triStar 6 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 7 0x1755438b287)))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g4_ok :
    ∃ ts, checkModelList modelsShard3_c22_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x59534a183 (.failContra10 2 2 7 0x185da40c2c4)))),
    (.triStar 6 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 6 0x55430a1c4)))),
    (.triStar 7 2 (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 7 0x154d240e246 (.failContra10 2 1 6 0x61744b143))))),
    (.triStar 5 0 (.triStar 7 2 (.triStar 8 0 (.triStar 4 2 (.triStar 8 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d440e246 (.failContra10 2 1 4 0x611303))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g5_ok :
    ∃ ts, checkModelList modelsShard3_c22_g5 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 6 2 (.triStar 6 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1a61744f388))))),
    (.triStar 6 2 (.triStar 4 0 (.triStar 6 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1a61744f388))))),
    (.triStar 8 0 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 1 6 0x59538b1c3 (.failContra10 2 2 7 0x1961744d284))))),
    (.triStar 8 1 (.triStar 4 2 (.triStar 6 2 (.triStar 5 1 (.triStar 7 1 (.failExc10 2 0 5 0x1348a243 (.failContra10 2 1 6 0x58c54d1c5)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g6_ok :
    ∃ ts, checkModelList modelsShard3_c22_g6 ts = true :=
  ⟨[
    (.triStar 6 2 (.triStar 3 0 (.triStar 6 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 6 2 (.triStar 5 1 (.triStar 6 1 (.triStar 7 1 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x185d140f388)))))),
    (.triStar 7 0 (.triStar 8 1 (.triStar 7 2 (.failExc10 3 0 7 0x1a5d240e246 (.failContra10 3 2 6 0x5943cb202))))),
    (.triStar 3 1 (.triStar 6 1 (.triStar 6 2 (.failExc10 2 1 6 0x58c54d1c5 (.failContra10 2 2 7 0x185d140f388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c22_g7_ok :
    ∃ ts, checkModelList modelsShard3_c22_g7 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.triStar 3 0 (.failExc10 2 1 6 0x59534c1c5 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 6 1 (.triStar 8 0 (.triStar 8 2 (.failExc10 2 0 7 0x1349438c247 (.failContra10 2 1 6 0x5d634a183))))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x54c58d1c5)))),
    (.triStar 5 1 (.triStar 6 2 (.failExc10 2 0 6 0x5132c9103 (.failContra10 2 1 6 0x59534c1c5))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c22` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c22_ok :
    ∃ ts, checkModelList modelsShard3_c22 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c22_g0_ok) certsShard3_c22_g1_ok) certsShard3_c22_g2_ok) certsShard3_c22_g3_ok) certsShard3_c22_g4_ok) certsShard3_c22_g5_ok) certsShard3_c22_g6_ok) certsShard3_c22_g7_ok

private theorem certsShard3_c23_g0_ok :
    ∃ ts, checkModelList modelsShard3_c23_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 8 2 (.failExc10 2 0 7 0x1349438c247 (.failContra10 2 2 6 0x69940f103))))),
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x154d240e246 (.failContra10 2 2 6 0x6993ca207)))),
    (.triStar 5 1 (.triStar 5 2 (.triStar 4 2 (.failExc10 2 0 8 0x4d250d40e246 (.failContra10 2 2 6 0x64a68f207))))),
    (.triStar 5 1 (.triStar 4 1 (.triStar 6 1 (.triStar 7 2 (.failExc10 2 0 6 0x51224b283 (.failContra10 2 1 6 0x58d1c6144))))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g1_ok :
    ∃ ts, checkModelList modelsShard3_c23_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 2 (.failExc10 2 0 7 0x144d22ca243 (.failContra10 2 1 6 0x58d1c6144)))),
    (.triStar 5 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d23c9204 (.failContra10 2 1 6 0x59438a1c5)))),
    (.triStar 8 0 (.triStar 7 1 (.triStar 8 2 (.failExc10 3 0 7 0x1749444d245 (.failContra10 3 2 6 0x55338a102))))),
    (.triStar 8 0 (.triStar 5 1 (.triStar 7 0 (.triStar 5 2 (.triStar 4 0 (.triStar 4 1 (.triStar 3 1 (.triStar 7 2 (.failExc10 2 0 5 0x13490386 (.failContra10 2 1 5 0x175912c3))))))))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g2_ok :
    ∃ ts, checkModelList modelsShard3_c23_g2 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 5 2 (.triStar 7 2 (.failExc10 2 0 7 0x154d240e246 (.failContra10 2 1 6 0x5d644b103))))),
    (.triStar 3 1 (.triStar 7 2 (.triStar 4 2 (.failExc10 2 0 7 0x144d244f345 (.failContra10 2 1 6 0x5d640c183))))),
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x144d530b287)))),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 0 6 0x489185103 (.failContra10 2 1 7 0x144d530b287))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g3_ok :
    ∃ ts, checkModelList modelsShard3_c23_g3 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 7 0x195da450388))))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 7 0x185d940f388)))),
    (.triStar 4 2 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x17658391408))))),
    (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 7 0x155123cc248 (.failContra10 2 1 6 0x5d634a183))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g4_ok :
    ∃ ts, checkModelList modelsShard3_c23_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 8 0x5d86513903c8))))),
    (.triStar 7 1 (.triStar 7 2 (.triStar 6 1 (.failExc10 2 0 7 0x155123cc248 (.failContra10 2 2 6 0x699450103))))),
    (.triStar 6 1 (.triStar 7 2 (.failExc10 2 1 6 0x61730a203 (.failContra10 2 2 6 0x69940f144)))),
    (.triStar 5 2 (.triStar 7 1 (.triStar 5 0 (.failExc10 2 1 6 0x59534c1c6 (.failContra10 2 2 7 0x195d8450388)))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g5_ok :
    ∃ ts, checkModelList modelsShard3_c23_g5 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 8 2 (.failExc10 3 0 7 0x1549944d245 (.failContra10 3 1 6 0x61430a1c2)))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x5132ca103 (.failContra10 2 1 6 0x59534c1c6)))),
    (.triStar 7 1 (.triStar 5 2 (.failExc10 2 0 6 0x5132ca103 (.failContra10 2 1 6 0x59534c1c6)))),
    (.triStar 5 0 (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23c9205 (.failContra10 2 1 7 0x1755838b286)))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g6_ok :
    ∃ ts, checkModelList modelsShard3_c23_g6 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 7 0x1549444d245 (.failContra10 2 1 6 0x5d630a203))))),
    (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289144 (.failContra10 2 2 7 0x1961740f388)))),
    (.triStar 4 2 (.triStar 7 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x19617450388))))),
    (.triStar 7 1 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 1 7 0x1759534c283 (.failContra10 2 2 6 0x699450144)))))
  ], by decide +kernel⟩

private theorem certsShard3_c23_g7_ok :
    ∃ ts, checkModelList modelsShard3_c23_g7 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 3 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d2289143 (.failContra10 2 2 7 0x1961740f388))))),
    (.triStar 5 1 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d2289103 (.failContra10 2 2 7 0x19617450388))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 6 1 (.triStar 8 1 (.triStar 2 1 (.triStar 7 0 (.triStar 7 2 (.failExc10 2 1 6 0x5d638c143 (.erase10 2 0 9 19 1 7 0x144cf2c9206 (.erase10 2 0 11 18 1 7 0x1448f2c9206 (.erase10 2 2 16 24 1 7 0x1961140a1c4 (.failExc10 3 0 7 0x154d238d24b (.failContra10 3 2 6 0x61640c285))))))))))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 7 1 (.triStar 7 2 (.triStar 4 0 (.triStar 6 0 (.failExc10 2 1 5 0x1758e303 (.failContra10 2 2 5 0x19611404))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c23` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c23_ok :
    ∃ ts, checkModelList modelsShard3_c23 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c23_g0_ok) certsShard3_c23_g1_ok) certsShard3_c23_g2_ok) certsShard3_c23_g3_ok) certsShard3_c23_g4_ok) certsShard3_c23_g5_ok) certsShard3_c23_g6_ok) certsShard3_c23_g7_ok

end ClassicalSchur.TriangleRamseyFour62
