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
# Mode-1 refutation certificates, shard 5, part 4 (chunks 6 to 7, 62 models, 342 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c6_g0_ok :
    ∃ ts, checkModelList modelsShard5_c6_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 1 (.failExc10 2 1 6 0x6163cd144 (.failContra10 2 2 6 0x5122c91c6)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x6163cd144 (.failContra10 2 2 6 0x6524091c6)))),
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x185923cd244 (.failContra10 2 2 6 0x65440b185)))),
    (.triStar 7 0 (.triStar 5 2 (.triStar 8 0 (.failExc10 2 1 7 0x174d23ca244 (.failContra10 2 2 6 0x69540b185)))))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g1_ok :
    ∃ ts, checkModelList modelsShard5_c6_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x1a55244c248 (.failContra10 2 2 6 0x65440b185))))),
    (.triStar 7 0 (.triStar 5 2 (.triStar 8 2 (.triStar 6 2 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 9 0x1851648b40f349 (.failContra10 2 1 6 0x65738c103)))))))),
    (.triStar 3 0 (.triStar 4 1 (.failExc10 2 1 6 0x6163cd144 (.failContra10 2 2 7 0x1951240b246)))),
    (.triStar 3 0 (.triStar 5 1 (.failExc10 2 1 6 0x6163cd144 (.failContra10 2 2 7 0x1951240b246))))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g2_ok :
    ∃ ts, checkModelList modelsShard5_c6_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 6 0x5923491c4 (.failContra10 2 2 6 0x65440b185)))),
    (.triStar 3 0 (.triStar 5 2 (.failExc10 2 1 6 0x5d23c91c4 (.failContra10 2 2 6 0x69540b185)))),
    (.triStar 7 0 (.triStar 4 2 (.triStar 7 1 (.failExc10 2 0 7 0x1755238c248 (.failContra10 2 1 6 0x6163cd103))))),
    (.triStar 3 0 (.triStar 4 1 (.triStar 8 0 (.failExc10 2 1 6 0x6163cd144 (.failContra10 2 2 7 0x1351228b246)))))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g3_ok :
    ∃ ts, checkModelList modelsShard5_c6_g3 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 3 0 9 0x195946103cd2c2 (.failContra10 3 2 6 0x69344a1c5))),
    (.triStar 5 2 (.triStar 8 2 (.triStar 4 1 (.failExc10 3 0 7 0x195573503c2 (.failContra10 3 1 6 0x612309184))))),
    (.triStar 5 0 (.triStar 8 2 (.triStar 4 1 (.failExc10 3 0 7 0x1955740f342 (.failContra10 3 2 6 0x51344a207))))),
    (.triStar 8 2 (.triStar 3 0 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 6 0x6163cd144))))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g4_ok :
    ∃ ts, checkModelList modelsShard5_c6_g4 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 0 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 7 0x144983cb244)))),
    (.triStar 6 1 (.triStar 3 1 (.triStar 5 2 (.failExc10 2 0 7 0x1a55244c247 (.failContra10 2 2 6 0x65340a205))))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 6 0x6163cd144)))),
    (.triStar 8 2 (.triStar 6 0 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 7 0x144983cb244))))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g5_ok :
    ∃ ts, checkModelList modelsShard5_c6_g5 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 5 2 (.triStar 7 0 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x185123cb244))))),
    (.triStar 6 1 (.triStar 5 0 (.triStar 5 2 (.failExc10 2 0 7 0x1a55244c247 (.failContra10 2 2 6 0x65340a206))))),
    (.triStar 6 0 (.triStar 7 2 (.triStar 4 1 (.failExc10 2 0 7 0x1755240f248 (.failContra10 2 1 6 0x69838c103))))),
    (.triStar 6 0 (.triStar 8 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 7 0x144983cb244))))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g6_ok :
    ∃ ts, checkModelList modelsShard5_c6_g6 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x184943cb244))))),
    (.triStar 8 1 (.triStar 8 2 (.triStar 3 1 (.failExc10 2 0 7 0x17692391247 (.failContra10 2 2 6 0x65340a185))))),
    (.triStar 6 0 (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 7 0x1755240f248 (.failContra10 2 1 6 0x69838c103))))),
    (.triStar 8 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 2 6 0x650206144)))
  ], by decide +kernel⟩

private theorem certsShard5_c6_g7_ok :
    ∃ ts, checkModelList modelsShard5_c6_g7 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 3 2 (.triStar 6 2 (.failExc10 4 0 7 0x15652310247 (.failContra10 4 1 6 0x69444b202))))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 6 0x6163cd144)))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 6 0x6163cd144)))),
    (.triStar 3 0 (.triStar 8 2 (.triStar 6 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 7 0x185923cd244)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c6` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c6_ok :
    ∃ ts, checkModelList modelsShard5_c6 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c6_g0_ok) certsShard5_c6_g1_ok) certsShard5_c6_g2_ok) certsShard5_c6_g3_ok) certsShard5_c6_g4_ok) certsShard5_c6_g5_ok) certsShard5_c6_g6_ok) certsShard5_c6_g7_ok

private theorem certsShard5_c7_g0_ok :
    ∃ ts, checkModelList modelsShard5_c7_g0 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 8 2 (.triStar 5 2 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x185123cb244))))),
    (.triStar 7 2 (.triStar 2 1 (.triStar 8 0 (.failExc10 3 0 6 0x65840f204 (.failContra10 3 2 7 0x1651334b285))))),
    (.triStar 3 2 (.triStar 5 1 (.failExc10 2 1 6 0x61438a204 (.failContra10 2 2 6 0x59344b1c6)))),
    (.triStar 3 0 (.triStar 8 2 (.triStar 7 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 7 0x185163cd2c4)))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g1_ok :
    ∃ ts, checkModelList modelsShard5_c7_g1 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 7 0x184943cb244))))),
    (.triStar 2 0 (.triStar 6 1 (.triStar 4 1 (.triStar 8 1 (.triStar 5 2 (.triStar 7 2 (.triStar 6 2 (.failExc10 2 1 6 0x60e206103 (.erase10 2 0 9 21 3 9 0x195d254c40f349 (.triStar 9 2 (.erase10 2 0 9 23 1 8 0x6525d030f349 (.erase10 2 0 9 23 3 6 0x357490549 (.erase10 2 0 12 18 2 7 0x155d2350309 (.erase10 2 0 12 21 1 7 0x155cd40f309 (.erase10 2 0 13 18 3 5 0x17352309 (.erase10 2 0 13 21 2 5 0x1241534c (.erase10 2 0 13 21 3 5 0x153cd309 (.erase10 2 0 15 21 3 4 0x5503cd (.failExc10 3 0 6 0x5503c81c4 (.failContra10 3 1 6 0x592449142)))))))))))))))))))),
    (.triStar 3 0 (.triStar 8 2 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 2 6 0x65540c144)))),
    (.triStar 5 2 (.triStar 4 0 (.triStar 3 1 (.failExc10 2 0 6 0x692449207 (.failContra10 2 1 7 0x185933cd283)))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g2_ok :
    ∃ ts, checkModelList modelsShard5_c7_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 4 2 (.triStar 7 0 (.failExc10 2 1 7 0x185133cb283 (.failContra10 2 2 6 0x69640c144))))),
    (.triStar 7 2 (.triStar 7 0 (.triStar 6 2 (.failExc10 2 0 6 0x69740f203 (.failContra10 2 1 8 0x4d649130a245))))),
    (.triStar 8 2 (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x69744e1c3 (.failContra10 2 1 7 0x1359228d246))))),
    (.triStar 5 2 (.triStar 3 1 (.failExc10 2 0 6 0x692449207 (.failContra10 2 1 6 0x59334a183))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g3_ok :
    ∃ ts, checkModelList modelsShard5_c7_g3 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 5 2 (.triStar 7 2 (.triStar 3 1 (.triStar 6 2 (.triStar 7 1 (.triStar 5 1 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 2 6 0x5911c6144 (.erase10 2 0 9 21 2 8 0x65748d3d0549 (.erase10 2 0 9 21 3 9 0x1a5d254d40f309 (.triStar 9 1 (.erase10 2 0 9 25 3 7 0x1954c40f349 (.erase10 2 0 9 26 3 7 0x1269740f309 (.triStar 26 2 (.erase10 2 0 12 18 3 5 0x1548f309 (.erase10 2 0 12 21 3 4 0x550309 (.erase10 2 0 12 25 1 5 0x15359309 (.erase10 2 0 12 25 3 4 0x652309 (.triStar 25 2 (.failExc10 3 0 6 0x5503ca207 (.failContra10 3 1 5 0x16252302))))))))))))))))))))))),
    (.triStar 7 2 (.triStar 6 0 (.failExc10 3 1 6 0x592409102 (.failContra10 3 2 6 0x6143cb205)))),
    (.triStar 7 2 (.triStar 6 2 (.triStar 7 0 (.failExc10 2 0 6 0x5d540f203 (.failContra10 2 1 7 0x1265328c245))))),
    (.triStar 4 2 (.triStar 5 0 (.triStar 8 0 (.failExc10 2 1 7 0x145932cd286 (.failContra10 2 2 6 0x65540c103)))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g4_ok :
    ∃ ts, checkModelList modelsShard5_c7_g4 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 4 2 (.triStar 6 2 (.triStar 7 2 (.triStar 4 0 (.triStar 3 2 (.triStar 4 1 (.triStar 5 1 (.triStar 6 1 (.triStar 8 1 (.failExc10 2 2 6 0x5911c6103 (.erase10 2 0 9 21 2 8 0x6525cd3d0549 (.erase10 2 0 9 21 3 8 0x65254f310349 (.triStar 9 1 (.triStar 21 1 (.erase10 2 0 9 25 3 7 0x1954c40f349 (.erase10 2 0 9 26 3 7 0x1269740f309 (.erase10 2 0 12 18 1 5 0x1548f309 (.erase10 2 0 12 18 3 5 0x1548f309 (.erase10 2 0 12 21 3 4 0x550309 (.erase10 2 0 12 25 1 5 0x15359309 (.erase10 2 0 12 25 3 4 0x652309 (.triStar 25 2 (.erase10 2 0 13 18 3 5 0x15352309 (.erase10 2 0 13 21 3 6 0x5503cd309 (.erase10 2 0 13 26 1 5 0x1a48d309 (.erase10 2 0 13 26 3 4 0x692349 (.triStar 13 2 (.failExc10 3 0 7 0x1855038d1c4 (.failContra10 3 1 5 0x1a591305)))))))))))))))))))))))))))))),
    (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 6 0x69744e183 (.failContra10 2 1 6 0x6163cd144)))),
    (.triStar 7 2 (.triStar 5 2 (.triStar 6 0 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 1 7 0x195523cc244))))),
    (.triStar 7 2 (.triStar 6 0 (.failExc10 2 0 6 0x69744e183 (.failContra10 2 1 7 0x154983cc244))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g5_ok :
    ∃ ts, checkModelList modelsShard5_c7_g5 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 3 0 (.triStar 6 0 (.failExc10 2 0 6 0x61644e183 (.failContra10 2 1 8 0x49954d24f304))))),
    (.triStar 6 2 (.triStar 2 0 (.failExc10 3 0 6 0x65840f204 (.failContra10 3 1 6 0x6924491c5)))),
    (.triStar 4 1 (.triStar 6 2 (.failExc10 2 0 7 0x1859240f247 (.failContra10 2 1 6 0x65538b204)))),
    (.triStar 7 2 (.triStar 5 1 (.failExc10 2 0 6 0x69744e183 (.failContra10 2 2 6 0x65440b1c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g6_ok :
    ∃ ts, checkModelList modelsShard5_c7_g6 ts = true :=
  ⟨[
    (.triStar 7 2 (.triStar 3 1 (.triStar 6 0 (.failExc10 2 0 6 0x692449206 (.failContra10 2 1 7 0x154d83cc283))))),
    (.triStar 5 2 (.triStar 3 1 (.triStar 7 0 (.failExc10 2 0 7 0x1649a40d247 (.failContra10 2 1 6 0x5532ca203))))),
    (.triStar 5 0 (.triStar 7 2 (.failExc10 2 0 6 0x69744e183 (.failContra10 2 1 7 0x154983cc244)))),
    (.triStar 6 2 (.triStar 2 1 (.triStar 6 0 (.failExc10 3 0 6 0x65840f204 (.failContra10 3 2 7 0x1655334c285)))))
  ], by decide +kernel⟩

private theorem certsShard5_c7_g7_ok :
    ∃ ts, checkModelList modelsShard5_c7_g7 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 7 2 (.failExc10 2 0 6 0x69744e183 (.failContra10 2 2 6 0x65440b1c5)))),
    (.triStar 4 0 (.triStar 4 2 (.triStar 6 0 (.failExc10 2 1 7 0x195533cc283 (.failContra10 2 2 6 0x5d440b1c5)))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c7` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c7_ok :
    ∃ ts, checkModelList modelsShard5_c7 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c7_g0_ok) certsShard5_c7_g1_ok) certsShard5_c7_g2_ok) certsShard5_c7_g3_ok) certsShard5_c7_g4_ok) certsShard5_c7_g5_ok) certsShard5_c7_g6_ok) certsShard5_c7_g7_ok

end ClassicalSchur.TriangleRamseyFour62
