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
# Mode-1 refutation certificates, shard 5, part 7 (chunks 12 to 13, 64 models, 254 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c12_g0_ok :
    ∃ ts, checkModelList modelsShard5_c12_g0 ts = true :=
  ⟨[
    (.triStar 9 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1649940e287 (.failContra10 2 1 6 0x55334b203))))),
    (.triStar 5 1 (.triStar 8 0 (.failExc10 2 1 6 0x5cf207144 (.failContra10 2 2 7 0x1549840d286)))),
    (.triStar 4 0 (.triStar 4 1 (.failExc10 2 1 6 0x5d23ca207 (.failContra10 2 2 6 0x55334b185)))),
    (.triStar 6 0 (.triStar 6 1 (.failExc10 2 0 6 0x65644e243 (.failContra10 2 1 6 0x55234a204))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g1_ok :
    ∃ ts, checkModelList modelsShard5_c12_g1 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x65644e203 (.failContra10 2 1 9 0x1755348f34b289))),
    (.triStar 3 0 (.failExc10 2 1 6 0x5943cd144 (.failContra10 2 2 6 0x5d240b1c6))),
    (.triStar 10 2 (.triStar 3 0 (.failExc10 2 0 6 0x61544e243 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 8 0 (.triStar 10 2 (.failExc10 2 0 6 0x61544e243 (.failContra10 2 1 6 0x5943cd144))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g2_ok :
    ∃ ts, checkModelList modelsShard5_c12_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 10 2 (.failExc10 2 0 6 0x61544e243 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 3 0 (.triStar 10 2 (.failExc10 2 0 6 0x61544e243 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 10 2 (.triStar 6 2 (.failExc10 2 0 6 0x61544e243 (.failContra10 2 1 6 0x51234b204)))),
    (.triStar 10 2 (.triStar 5 2 (.failExc10 2 0 6 0x55344e243 (.failContra10 2 1 6 0x5923cb204))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g3_ok :
    ∃ ts, checkModelList modelsShard5_c12_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 9 2 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 9 2 (.triStar 3 0 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 9 2 (.triStar 3 0 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 9 2 (.triStar 7 0 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 7 0x134963cc2c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g4_ok :
    ∃ ts, checkModelList modelsShard5_c12_g4 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 7 0x174d23cc2c4))))),
    (.triStar 3 1 (.failExc10 2 0 6 0x61244b288 (.failContra10 2 2 6 0x5d0247185))),
    (.triStar 8 2 (.triStar 4 1 (.failExc10 2 0 7 0x1651240f2c9 (.failContra10 2 1 6 0x5ce287103)))),
    (.triStar 7 0 (.triStar 9 2 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x5943cd144))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g5_ok :
    ∃ ts, checkModelList modelsShard5_c12_g5 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 10 2 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 10 2 (.triStar 6 2 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x51234b1c4)))),
    (.triStar 9 2 (.triStar 5 2 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 6 0x5d23cb1c4)))),
    (.triStar 8 2 (.triStar 4 1 (.failExc10 2 0 7 0x1651240f2c9 (.failContra10 2 1 6 0x5d338c284))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g6_ok :
    ∃ ts, checkModelList modelsShard5_c12_g6 ts = true :=
  ⟨[
    (.triStar 10 2 (.triStar 3 0 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x5943cd144)))),
    (.triStar 5 0 (.triStar 10 2 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 2 6 0x5d340c246)))),
    (.triStar 9 2 (.triStar 5 2 (.failExc10 2 0 6 0x59444e203 (.failContra10 2 1 6 0x5d23cb1c4)))),
    (.triStar 10 2 (.triStar 5 2 (.failExc10 2 0 6 0x61544e203 (.failContra10 2 1 6 0x51234b1c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c12_g7_ok :
    ∃ ts, checkModelList modelsShard5_c12_g7 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x61544e1c3 (.failContra10 2 1 6 0x5943cd284))),
    (.triStar 8 2 (.failExc10 2 0 6 0x61544e1c3 (.failContra10 2 1 6 0x5943cd284))),
    (.triStar 8 2 (.triStar 3 1 (.failExc10 2 0 6 0x61244b247 (.failContra10 2 1 6 0x5943cd283)))),
    (.triStar 8 2 (.failExc10 2 0 6 0x61544e1c3 (.failContra10 2 1 6 0x5943cd284)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c12` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c12_ok :
    ∃ ts, checkModelList modelsShard5_c12 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c12_g0_ok) certsShard5_c12_g1_ok) certsShard5_c12_g2_ok) certsShard5_c12_g3_ok) certsShard5_c12_g4_ok) certsShard5_c12_g5_ok) certsShard5_c12_g6_ok) certsShard5_c12_g7_ok

private theorem certsShard5_c13_g0_ok :
    ∃ ts, checkModelList modelsShard5_c13_g0 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 7 0 (.failExc10 2 0 6 0x5d544e1c3 (.failContra10 2 1 6 0x51234b284)))),
    (.triStar 8 2 (.failExc10 2 0 6 0x61544e1c3 (.failContra10 2 1 6 0x5943cd284))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g1_ok :
    ∃ ts, checkModelList modelsShard5_c13_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 8 1 (.triStar 3 0 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g2_ok :
    ∃ ts, checkModelList modelsShard5_c13_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 8 1 (.triStar 9 2 (.triStar 7 0 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 7 0x134963cc2c4))))),
    (.triStar 5 2 (.triStar 8 0 (.triStar 8 1 (.failExc10 2 0 6 0x5d444d283 (.failContra10 2 1 7 0x164d23cc2c4))))),
    (.triStar 5 2 (.failExc10 2 0 6 0x51234b288 (.failContra10 2 2 6 0x5d0247185)))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g3_ok :
    ∃ ts, checkModelList modelsShard5_c13_g3 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 8 1 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 8 1 (.triStar 6 2 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x55238b1c4)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444d283 (.failContra10 2 1 6 0x5923cb1c4)))),
    (.triStar 4 2 (.triStar 8 2 (.triStar 4 1 (.failExc10 2 0 7 0x165123d02c9 (.failContra10 2 1 6 0x61334c283)))))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g4_ok :
    ∃ ts, checkModelList modelsShard5_c13_g4 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 3 0 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 8 1 (.triStar 5 0 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 2 6 0x5d340c246)))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 6 0x5d444d283 (.failContra10 2 1 6 0x5923cb1c4)))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 6 0x61444d283 (.failContra10 2 1 6 0x55238b1c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g5_ok :
    ∃ ts, checkModelList modelsShard5_c13_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x61344c289 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 8 0 (.triStar 3 2 (.failExc10 2 0 6 0x61344c289 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x61344c289 (.failContra10 2 1 6 0x5953ce144)))),
    (.triStar 3 0 (.failExc10 2 0 6 0x611289203 (.failContra10 2 1 6 0x5953ce144)))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g6_ok :
    ∃ ts, checkModelList modelsShard5_c13_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x611289203 (.failContra10 2 1 6 0x5953ce144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x611289203 (.failContra10 2 1 6 0x5953ce144))),
    (.triStar 10 1 (.triStar 7 0 (.failExc10 2 0 6 0x61244b248 (.failContra10 2 2 6 0x5d440d185)))),
    (.triStar 10 1 (.triStar 9 1 (.triStar 5 2 (.triStar 8 2 (.triStar 4 1 (.triStar 7 1 (.failExc10 2 0 9 0x1751648d40f38b (.failContra10 2 2 6 0x55344c206))))))))
  ], by decide +kernel⟩

private theorem certsShard5_c13_g7_ok :
    ∃ ts, checkModelList modelsShard5_c13_g7 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 10 1 (.failExc10 2 0 6 0x61244b248 (.failContra10 2 1 6 0x5953ce103)))),
    (.triStar 3 1 (.triStar 7 0 (.failExc10 2 0 6 0x61244b248 (.failContra10 2 1 6 0x5953ce103)))),
    (.triStar 5 2 (.triStar 9 0 (.failExc10 2 0 6 0x611289203 (.failContra10 2 1 7 0x154d238c2c7)))),
    (.triStar 10 1 (.triStar 5 2 (.failExc10 2 0 6 0x61244b248 (.failContra10 2 1 6 0x55338c1c3))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c13` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c13_ok :
    ∃ ts, checkModelList modelsShard5_c13 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c13_g0_ok) certsShard5_c13_g1_ok) certsShard5_c13_g2_ok) certsShard5_c13_g3_ok) certsShard5_c13_g4_ok) certsShard5_c13_g5_ok) certsShard5_c13_g6_ok) certsShard5_c13_g7_ok

end ClassicalSchur.TriangleRamseyFour62
