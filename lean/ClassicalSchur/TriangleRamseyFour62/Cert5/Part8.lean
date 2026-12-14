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
# Mode-1 refutation certificates, shard 5, part 8 (chunks 14 to 15, 64 models, 236 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c14_g0_ok :
    ∃ ts, checkModelList modelsShard5_c14_g0 ts = true :=
  ⟨[
    (.failExc10 2 1 6 0x4cc289183 (.failContra10 2 2 6 0x551207144)),
    (.triStar 7 2 (.triStar 8 0 (.triStar 8 2 (.failExc10 2 0 6 0x61640f243 (.failContra10 2 1 7 0x1355230d2c5))))),
    (.triStar 3 0 (.failExc10 2 0 6 0x6112891c3 (.failContra10 2 1 6 0x5953ce144))),
    (.triStar 8 2 (.triStar 7 0 (.failExc10 2 0 6 0x6112891c3 (.failContra10 2 1 7 0x144963cd2c4))))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g1_ok :
    ∃ ts, checkModelList modelsShard5_c14_g1 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 6 1 (.failExc10 2 0 6 0x61244b247 (.failContra10 2 2 6 0x5d340c205)))),
    (.triStar 7 2 (.triStar 4 1 (.failExc10 2 0 7 0x1755240f2c8 (.failContra10 2 1 6 0x50c289103)))),
    (.triStar 3 0 (.failExc10 2 0 6 0x6112891c3 (.failContra10 2 1 6 0x5953ce144))),
    (.triStar 10 1 (.triStar 5 0 (.failExc10 2 0 6 0x61244b247 (.failContra10 2 2 6 0x5d340c206))))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g2_ok :
    ∃ ts, checkModelList modelsShard5_c14_g2 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 6 0 (.failExc10 2 0 6 0x6112891c3 (.failContra10 2 1 7 0x144963cd2c4)))),
    (.triStar 10 1 (.triStar 4 1 (.failExc10 2 0 6 0x61244b247 (.failContra10 2 2 6 0x5d340c185)))),
    (.triStar 10 1 (.triStar 4 1 (.triStar 9 2 (.failExc10 2 0 7 0x1755240f2c8 (.failContra10 2 2 6 0x59444d1c5))))),
    (.triStar 5 2 (.failExc10 2 0 6 0x6112891c3 (.failContra10 2 1 6 0x55238b184)))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g3_ok :
    ∃ ts, checkModelList modelsShard5_c14_g3 ts = true :=
  ⟨[
    (.triStar 4 1 (.triStar 7 2 (.failExc10 2 0 7 0x1755240f2c8 (.failContra10 2 1 6 0x50d289103)))),
    (.triStar 4 1 (.failExc10 2 1 6 0x58f248144 (.failContra10 2 2 6 0x51234b1c6))),
    (.triStar 5 1 (.failExc10 2 1 6 0x58f248144 (.failContra10 2 2 6 0x5d240b1c6))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x5933cc244))))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g4_ok :
    ∃ ts, checkModelList modelsShard5_c14_g4 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x5933cc244)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x58f247144))),
    (.triStar 9 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e283 (.failContra10 2 1 6 0x5923cb1c4)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x58f247144)))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g5_ok :
    ∃ ts, checkModelList modelsShard5_c14_g5 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 7 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x51234b244)))),
    (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x5943cd244)))),
    (.triStar 7 1 (.triStar 7 0 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x51234b244)))),
    (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x55238b287 (.failContra10 2 1 6 0x5943cd243))))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g6_ok :
    ∃ ts, checkModelList modelsShard5_c14_g6 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 7 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x51234b244)))),
    (.triStar 9 2 (.triStar 7 1 (.failExc10 2 0 6 0x61544e283 (.failContra10 2 1 6 0x5d23cb184)))),
    (.triStar 4 2 (.triStar 7 2 (.failExc10 2 0 6 0x61444d288 (.failContra10 2 1 6 0x5933cc243)))),
    (.triStar 10 1 (.triStar 4 2 (.failExc10 2 0 6 0x61244b207 (.failContra10 2 1 6 0x5943cd243))))
  ], by decide +kernel⟩

private theorem certsShard5_c14_g7_ok :
    ∃ ts, checkModelList modelsShard5_c14_g7 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 0 6 0x61244b207 (.failContra10 2 1 6 0x58f246103))),
    (.triStar 10 1 (.failExc10 2 0 6 0x61544e243 (.failContra10 2 2 6 0x5d340c205))),
    (.triStar 3 0 (.triStar 11 2 (.failExc10 2 0 6 0x5d444e283 (.failContra10 2 1 6 0x5533cd144)))),
    (.triStar 3 0 (.triStar 11 2 (.failExc10 2 0 6 0x5d444e283 (.failContra10 2 1 6 0x5533cd144))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c14` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c14_ok :
    ∃ ts, checkModelList modelsShard5_c14 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c14_g0_ok) certsShard5_c14_g1_ok) certsShard5_c14_g2_ok) certsShard5_c14_g3_ok) certsShard5_c14_g4_ok) certsShard5_c14_g5_ok) certsShard5_c14_g6_ok) certsShard5_c14_g7_ok

private theorem certsShard5_c15_g0_ok :
    ∃ ts, checkModelList modelsShard5_c15_g0 ts = true :=
  ⟨[
    (.triStar 10 2 (.triStar 3 0 (.failExc10 2 0 6 0x5d444e243 (.failContra10 2 1 6 0x5533cd144)))),
    (.triStar 8 0 (.triStar 10 2 (.failExc10 2 0 6 0x5d444e243 (.failContra10 2 1 6 0x5533cd144)))),
    (.triStar 8 0 (.triStar 10 2 (.failExc10 2 0 6 0x5d444e243 (.failContra10 2 1 6 0x5533cd144)))),
    (.triStar 11 2 (.triStar 3 0 (.failExc10 2 0 6 0x5d444e243 (.failContra10 2 1 6 0x5533cd144))))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g1_ok :
    ∃ ts, checkModelList modelsShard5_c15_g1 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 2 0 6 0x5d444e203 (.failContra10 2 1 6 0x5533cd2c4))),
    (.triStar 9 2 (.failExc10 2 0 6 0x5d444e203 (.failContra10 2 1 6 0x5533cd2c4))),
    (.triStar 9 2 (.failExc10 2 0 6 0x5d444e203 (.failContra10 2 1 6 0x5533cd2c4))),
    (.triStar 9 2 (.failExc10 2 0 6 0x5d444e203 (.failContra10 2 1 6 0x5533cd2c4)))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g2_ok :
    ∃ ts, checkModelList modelsShard5_c15_g2 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 3 1 (.failExc10 2 0 6 0x5d244c288 (.failContra10 2 1 6 0x5533cd2c3)))),
    (.triStar 4 1 (.failExc10 2 0 6 0x51240c2c9 (.failContra10 2 1 6 0x5ce287103))),
    (.triStar 3 0 (.triStar 10 1 (.failExc10 2 0 6 0x5d344d2c3 (.failContra10 2 1 6 0x5543ce144)))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 0 6 0x5d344d2c3 (.failContra10 2 1 6 0x5543ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g3_ok :
    ∃ ts, checkModelList modelsShard5_c15_g3 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 9 1 (.failExc10 2 0 6 0x5d344d2c3 (.failContra10 2 1 6 0x5543ce144)))),
    (.triStar 9 1 (.triStar 3 0 (.failExc10 2 0 6 0x5d344d2c3 (.failContra10 2 1 6 0x5543ce144)))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 0 6 0x5d344d2c3 (.failContra10 2 1 6 0x5543ce144)))),
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x5d244c2ca (.failContra10 2 1 6 0x5543ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g4_ok :
    ∃ ts, checkModelList modelsShard5_c15_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x5d12ca243 (.failContra10 2 1 6 0x5543ce144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x5d12ca243 (.failContra10 2 1 6 0x5543ce144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x5d12ca243 (.failContra10 2 1 6 0x5543ce144))),
    (.triStar 6 2 (.failExc10 2 0 6 0x5d12ca243 (.failContra10 2 1 6 0x51238c204)))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g5_ok :
    ∃ ts, checkModelList modelsShard5_c15_g5 ts = true :=
  ⟨[
    (.triStar 5 2 (.failExc10 2 0 6 0x4d12ca243 (.failContra10 2 1 6 0x5523cc204))),
    (.triStar 11 1 (.triStar 8 0 (.failExc10 2 0 6 0x5d244c289 (.failContra10 2 1 6 0x5543ce103)))),
    (.triStar 3 1 (.triStar 11 1 (.triStar 5 2 (.triStar 6 2 (.triStar 7 1 (.triStar 4 1 (.failExc10 2 0 9 0x1655348d40f38c (.failContra10 2 2 6 0x511248185)))))))),
    (.triStar 3 0 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 6 0x5543ce144)))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g6_ok :
    ∃ ts, checkModelList modelsShard5_c15_g6 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 6 0x5543ce144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 6 0x5543ce144))),
    (.triStar 9 2 (.triStar 7 0 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 7 0x134953cd304)))),
    (.triStar 5 2 (.triStar 8 0 (.failExc10 2 0 6 0x5112ca203 (.failContra10 2 1 7 0x164d23cd304))))
  ], by decide +kernel⟩

private theorem certsShard5_c15_g7_ok :
    ∃ ts, checkModelList modelsShard5_c15_g7 ts = true :=
  ⟨[
    (.triStar 11 1 (.failExc10 2 0 6 0x5d244c288 (.failContra10 2 2 6 0x590247185))),
    (.triStar 11 1 (.triStar 8 2 (.triStar 4 1 (.failExc10 2 0 7 0x1651240f309 (.failContra10 2 2 6 0x55344d206))))),
    (.triStar 7 0 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 6 0x5543ce144))),
    (.triStar 6 2 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 6 0x51238c1c4)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c15` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c15_ok :
    ∃ ts, checkModelList modelsShard5_c15 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c15_g0_ok) certsShard5_c15_g1_ok) certsShard5_c15_g2_ok) certsShard5_c15_g3_ok) certsShard5_c15_g4_ok) certsShard5_c15_g5_ok) certsShard5_c15_g6_ok) certsShard5_c15_g7_ok

end ClassicalSchur.TriangleRamseyFour62
