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
# Mode-1 refutation certificates, shard 4, part 9 (chunks 28 to 29, 64 models, 379 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c28_g0_ok :
    ∃ ts, checkModelList modelsShard4_c28_g0 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 0 6 0x615289203 (.failContra10 2 2 6 0x69158f1c6)))))),
    (.triStar 3 0 (.triStar 7 2 (.failExc10 2 1 7 0x195d238d305 (.failContra10 2 2 6 0x69158f1c6)))),
    (.triStar 7 2 (.failExc10 2 0 9 0x1b61650b289203 (.failContra10 2 1 6 0x5d238d144))),
    (.triStar 3 0 (.failExc10 2 0 9 0x1b61650b289203 (.failContra10 2 1 6 0x65738d144)))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g1_ok :
    ∃ ts, checkModelList modelsShard4_c28_g1 ts = true :=
  ⟨[
    (.triStar 2 1 (.failExc10 4 0 9 0x166974cd44b245 (.failContra10 4 2 6 0x61540c183))),
    (.triStar 5 0 (.triStar 7 0 (.triStar 3 0 (.triStar 4 0 (.triStar 8 1 (.failExc10 2 1 7 0x1348c2ca248 (.failContra10 2 2 6 0x61644f38d))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 6 0 (.triStar 7 0 (.triStar 7 2 (.failExc10 2 1 6 0x5922cc288 (.failContra10 2 2 7 0x175543d134e)))))))),
    (.triStar 5 0 (.failExc10 2 0 6 0x609185103 (.failContra10 2 1 6 0x59230a207)))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g2_ok :
    ∃ ts, checkModelList modelsShard4_c28_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x689185103 (.failContra10 2 1 6 0x59230a207))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.triStar 8 0 (.failExc10 2 0 6 0x5c9185103 (.failContra10 2 1 5 0x1948b287)))))),
    (.triStar 4 0 (.failExc10 2 0 6 0x609185103 (.failContra10 2 1 6 0x59230a207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x649185103 (.failContra10 2 1 6 0x61230a207)))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g3_ok :
    ∃ ts, checkModelList modelsShard4_c28_g3 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 8 2 (.triStar 3 1 (.triStar 8 1 (.triStar 6 2 (.triStar 5 2 (.failExc10 2 0 8 0x5974893cd287 (.failContra10 2 1 5 0x184ce2c3)))))))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x68a5c9143 (.failContra10 2 1 6 0x61630b1c6)))),
    (.triStar 6 1 (.triStar 3 2 (.triStar 4 2 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 5 0x195ca243 (.failContra10 2 1 5 0x1648c2c6))))))),
    (.triStar 6 0 (.triStar 4 2 (.triStar 5 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 6 0x5d230b207)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g4_ok :
    ∃ ts, checkModelList modelsShard4_c28_g4 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 8 1 (.failExc10 2 0 7 0x1548f2c9347 (.failContra10 2 1 6 0x64e206143)))),
    (.triStar 4 2 (.triStar 5 1 (.triStar 7 1 (.triStar 8 1 (.triStar 7 2 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 6 0x5d230b206))))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 6 0x5cc207185)))))),
    (.triStar 4 1 (.triStar 7 1 (.triStar 8 1 (.triStar 3 1 (.triStar 5 1 (.failExc10 2 1 6 0x5cc207185 (.failContra10 2 2 7 0x144d238f351)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g5_ok :
    ∃ ts, checkModelList modelsShard4_c28_g5 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x5d52c9103 (.failContra10 2 1 6 0x60c207185))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 6 2 (.triStar 7 0 (.triStar 8 0 (.triStar 8 2 (.failExc10 2 0 8 0x59568e250307 (.failContra10 2 1 5 0x174912c3)))))))),
    (.triStar 3 0 (.triStar 4 0 (.triStar 7 0 (.triStar 6 0 (.triStar 8 0 (.failExc10 2 0 6 0x609185103 (.failContra10 2 2 7 0x165543d134e))))))),
    (.triStar 2 2 (.triStar 3 0 (.triStar 4 0 (.triStar 6 0 (.triStar 6 1 (.triStar 5 0 (.triStar 4 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x689185103 (.erase10 2 2 13 19 1 7 0x11394556353 (.erase10 2 2 13 20 3 6 0x5943ce44d (.erase10 2 2 13 21 3 7 0x135543d138d (.erase10 2 2 14 19 1 6 0x45455338d (.erase10 2 2 14 20 3 6 0x55445038d (.erase10 2 2 14 22 3 4 0x5944ce (.triStar 14 1 (.erase10 2 2 15 22 3 4 0x58f38d (.failExc10 3 0 5 0xa6563c2 (.failContra10 3 1 6 0x48c54e1c6))))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g6_ok :
    ∃ ts, checkModelList modelsShard4_c28_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 1 (.triStar 4 0 (.triStar 5 0 (.triStar 7 1 (.failExc10 2 0 6 0x5c9185103 (.failContra10 2 2 9 0x1651a4ce35140f))))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 7 1 (.triStar 5 2 (.triStar 3 1 (.triStar 6 1 (.failExc10 2 0 9 0x154976893cb28d (.failContra10 2 1 6 0x60c4ce1c6)))))))),
    (.triStar 5 1 (.triStar 3 0 (.triStar 4 0 (.triStar 7 0 (.triStar 8 0 (.failExc10 2 0 6 0x616289103 (.failContra10 2 1 5 0x1948c2c6))))))),
    (.triStar 3 1 (.triStar 6 2 (.failExc10 2 0 6 0x617289144 (.failContra10 2 1 6 0x48c64b207))))
  ], by decide +kernel⟩

private theorem certsShard4_c28_g7_ok :
    ∃ ts, checkModelList modelsShard4_c28_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x698289143 (.failContra10 2 1 6 0x48b5cc207)))),
    (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 8 0x5574893cd2c6 (.failContra10 2 1 6 0x59330a1c3)))),
    (.triStar 6 2 (.triStar 4 1 (.failExc10 2 0 6 0x697289143 (.failContra10 2 1 6 0x48c60b207)))),
    (.triStar 4 2 (.triStar 6 2 (.failExc10 2 0 6 0x697289143 (.failContra10 2 1 6 0x61530b207))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c28` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c28_ok :
    ∃ ts, checkModelList modelsShard4_c28 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c28_g0_ok) certsShard4_c28_g1_ok) certsShard4_c28_g2_ok) certsShard4_c28_g3_ok) certsShard4_c28_g4_ok) certsShard4_c28_g5_ok) certsShard4_c28_g6_ok) certsShard4_c28_g7_ok

private theorem certsShard4_c29_g0_ok :
    ∃ ts, checkModelList modelsShard4_c29_g0 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 7 1 (.triStar 3 2 (.failExc10 2 0 8 0x69260d24f2c6 (.failContra10 2 2 6 0x5d5450103))))),
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1649824f347 (.failContra10 2 1 6 0x65338c185))))),
    (.triStar 4 2 (.triStar 8 0 (.failExc10 2 0 6 0x60968a143 (.failContra10 2 1 6 0x59230b1c6)))),
    (.triStar 7 1 (.triStar 4 0 (.triStar 8 1 (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x54c207185 (.failContra10 2 2 9 0x144995913d034e)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g1_ok :
    ∃ ts, checkModelList modelsShard4_c29_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x6162c9103 (.failContra10 2 1 6 0x48c207185))),
    (.triStar 6 2 (.triStar 3 0 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 1 6 0x48b5d1143 (.failContra10 2 2 6 0x5593cc284)))))),
    (.triStar 5 0 (.triStar 7 1 (.triStar 4 1 (.failExc10 2 0 7 0x1548f309346 (.failContra10 2 1 6 0x65738b1c3))))),
    (.triStar 2 2 (.triStar 2 0 (.triStar 6 1 (.triStar 7 1 (.triStar 5 1 (.triStar 8 1 (.triStar 6 0 (.failExc10 2 1 6 0x48c207185 (.erase10 2 2 13 20 3 6 0x55439134f (.erase10 2 2 13 21 0 6 0x55140e3cd (.erase10 2 2 13 21 3 5 0x144153cd (.erase10 2 2 13 25 0 7 0x195103d138d (.erase10 2 2 13 25 3 5 0x193d444d (.triStar 13 1 (.erase10 2 2 14 19 0 7 0x135103d138d (.erase10 2 2 14 19 3 5 0x1545338d (.triStar 19 1 (.failExc10 3 0 5 0x19590382 (.failContra10 3 1 7 0x1760c2d1285)))))))))))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g2_ok :
    ∃ ts, checkModelList modelsShard4_c29_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 7 0x155d230f346 (.failContra10 2 1 6 0x61438a1c5)))))),
    (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.triStar 4 1 (.triStar 5 1 (.failExc10 2 0 7 0x1a54b28c243 (.failContra10 2 2 7 0x144d238f351))))))),
    (.triStar 4 1 (.triStar 5 1 (.triStar 8 1 (.triStar 6 1 (.triStar 7 1 (.triStar 8 0 (.triStar 3 0 (.failExc10 2 0 7 0x1754b30a243 (.failContra10 2 2 8 0x51348e3513d6))))))))),
    (.triStar 7 0 (.triStar 4 0 (.triStar 5 2 (.triStar 6 0 (.triStar 7 2 (.failExc10 2 0 6 0x69840e206 (.failContra10 2 1 5 0x174912c3)))))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g3_ok :
    ∃ ts, checkModelList modelsShard4_c29_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 4 0 (.triStar 6 2 (.triStar 7 0 (.failExc10 5 0 6 0x55238c103 (.failContra10 5 1 6 0x61740f282)))))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x5c968a143 (.failContra10 2 1 6 0x61634b1c6)))),
    (.triStar 3 2 (.triStar 4 2 (.triStar 5 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 5 0x1960a243 (.failContra10 2 1 5 0x174cd2c6))))))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 6 0x60968a143 (.failContra10 2 2 8 0x59350e4503c8)))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g4_ok :
    ∃ ts, checkModelList modelsShard4_c29_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 1 (.triStar 7 1 (.triStar 6 1 (.triStar 8 0 (.failExc10 2 1 6 0x65238c185 (.failContra10 2 2 7 0x13591290344))))))),
    (.triStar 4 2 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x60968a143 (.failContra10 2 2 8 0x59350e4503c8))))),
    (.triStar 6 2 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x5d434c1c5 (.failContra10 2 2 8 0x5924ce4503c8))))),
    (.triStar 6 2 (.triStar 7 1 (.triStar 3 1 (.failExc10 2 1 6 0x5d434c1c5 (.failContra10 2 2 7 0x1365140f388)))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g5_ok :
    ∃ ts, checkModelList modelsShard4_c29_g5 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x5d52c9103 (.failContra10 2 1 6 0x61234c1c5)))),
    (.triStar 6 1 (.triStar 6 2 (.triStar 8 2 (.failExc10 2 0 7 0x1651a40d247 (.failContra10 2 1 6 0x48b5d1143))))),
    (.triStar 5 1 (.triStar 8 2 (.failExc10 2 0 6 0x5ca609103 (.failContra10 2 1 6 0x65630b1c6)))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 3 2 (.failExc10 2 0 7 0x1a5d43cc248 (.failContra10 2 1 6 0x60e1c6143)))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g6_ok :
    ∃ ts, checkModelList modelsShard4_c29_g6 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 4 2 (.triStar 8 1 (.triStar 3 1 (.triStar 4 0 (.triStar 7 1 (.failExc10 2 0 5 0x1a5ca243 (.failContra10 2 2 5 0x144d13c8)))))))),
    (.triStar 7 0 (.triStar 6 1 (.triStar 4 2 (.triStar 8 1 (.triStar 7 1 (.failExc10 2 0 5 0x1a5ca243 (.failContra10 2 1 6 0x61634c185))))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 1 6 0x61634c185 (.failContra10 2 2 8 0x65448f450388))))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 7 0 (.triStar 8 0 (.triStar 3 1 (.triStar 5 1 (.triStar 7 2 (.triStar 8 2 (.failExc10 2 0 9 0x1a61648d40e309 (.failContra10 2 1 5 0x174d12c3))))))))))
  ], by decide +kernel⟩

private theorem certsShard4_c29_g7_ok :
    ∃ ts, checkModelList modelsShard4_c29_g7 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 4 2 (.triStar 5 1 (.triStar 8 1 (.triStar 7 1 (.failExc10 2 0 5 0x1a60a243 (.failContra10 2 1 6 0x5d234c1c6))))))),
    (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x48c58d1c6 (.failContra10 2 2 7 0x144d74503c8)))),
    (.triStar 4 0 (.triStar 7 1 (.failExc10 2 1 6 0x48d54c1c6 (.failContra10 2 2 7 0x165134503c8)))),
    (.triStar 4 0 (.triStar 3 2 (.triStar 8 0 (.triStar 6 0 (.triStar 6 1 (.failExc10 2 0 6 0x6153c9205 (.failContra10 2 1 6 0x50e5cb307)))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c29` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c29_ok :
    ∃ ts, checkModelList modelsShard4_c29 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c29_g0_ok) certsShard4_c29_g1_ok) certsShard4_c29_g2_ok) certsShard4_c29_g3_ok) certsShard4_c29_g4_ok) certsShard4_c29_g5_ok) certsShard4_c29_g6_ok) certsShard4_c29_g7_ok

end ClassicalSchur.TriangleRamseyFour62
