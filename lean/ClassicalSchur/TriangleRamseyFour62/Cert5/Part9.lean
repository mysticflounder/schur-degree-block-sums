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
# Mode-1 refutation certificates, shard 5, part 9 (chunks 16 to 17, 64 models, 208 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c16_g0_ok :
    ∃ ts, checkModelList modelsShard5_c16_g0 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 4 1 (.failExc10 2 0 7 0x1651240f309 (.failContra10 2 1 6 0x4cd2ca103)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x5112ca203 (.failContra10 2 1 6 0x5923cc1c4))),
    (.triStar 5 2 (.failExc10 2 0 6 0x5d12ca203 (.failContra10 2 1 6 0x51238c1c4))),
    (.triStar 3 0 (.failExc10 2 1 6 0x54f289144 (.failContra10 2 2 6 0x59340d1c6)))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g1_ok :
    ∃ ts, checkModelList modelsShard5_c16_g1 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 9 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x5523cc284)))),
    (.triStar 9 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x54f288144))),
    (.triStar 9 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x54f288144))),
    (.triStar 9 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x54f288144)))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g2_ok :
    ∃ ts, checkModelList modelsShard5_c16_g2 ts = true :=
  ⟨[
    (.triStar 10 2 (.triStar 9 1 (.failExc10 2 0 6 0x59344e2c3 (.failContra10 2 1 6 0x5523cc204)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x5533cd284)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x5533cd284)))),
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x5533cd284))))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g3_ok :
    ∃ ts, checkModelList modelsShard5_c16_g3 ts = true :=
  ⟨[
    (.triStar 8 0 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x4d234c284)))),
    (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x51238c2c8 (.failContra10 2 1 6 0x5533cd283)))),
    (.triStar 4 2 (.triStar 4 1 (.failExc10 2 0 6 0x51240c289 (.failContra10 2 1 6 0x5d338d2c3)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x54f287144)))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g4_ok :
    ∃ ts, checkModelList modelsShard5_c16_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x5523cc287)))),
    (.triStar 10 2 (.triStar 8 1 (.failExc10 2 0 6 0x5d444e2c3 (.failContra10 2 1 6 0x5923cc1c4)))),
    (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 6 0x5d344d2c9 (.failContra10 2 1 6 0x5523cc284)))),
    (.triStar 3 2 (.failExc10 2 0 6 0x5d344d2c9 (.failContra10 2 1 6 0x54f288144)))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g5_ok :
    ∃ ts, checkModelList modelsShard5_c16_g5 ts = true :=
  ⟨[
    (.triStar 5 2 (.failExc10 2 0 6 0x5d12c9203 (.failContra10 2 1 6 0x5533cd284))),
    (.triStar 5 2 (.failExc10 2 0 6 0x5d12c9203 (.failContra10 2 1 6 0x5533cd284))),
    (.triStar 11 1 (.triStar 4 2 (.failExc10 2 0 6 0x5d244c248 (.failContra10 2 1 6 0x5533cd283)))),
    (.failExc10 2 0 6 0x5d12c9203 (.failContra10 2 1 6 0x54f287144))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g6_ok :
    ∃ ts, checkModelList modelsShard5_c16_g6 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 0 6 0x5d244c248 (.failContra10 2 1 6 0x54f287103))),
    (.triStar 3 1 (.failExc10 2 0 6 0x5d244c248 (.failContra10 2 1 6 0x54f287103))),
    (.triStar 8 2 (.failExc10 2 0 6 0x5d12c91c3 (.failContra10 2 1 6 0x5543ce284))),
    (.triStar 5 2 (.failExc10 2 0 6 0x5d12c91c3 (.failContra10 2 1 6 0x5543ce284)))
  ], by decide +kernel⟩

private theorem certsShard5_c16_g7_ok :
    ∃ ts, checkModelList modelsShard5_c16_g7 ts = true :=
  ⟨[
    (.triStar 11 1 (.triStar 4 2 (.failExc10 2 0 6 0x5d244c247 (.failContra10 2 1 6 0x5543ce283)))),
    (.triStar 11 1 (.triStar 4 2 (.failExc10 2 0 6 0x5d444e283 (.failContra10 2 1 6 0x5533cd2c5)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x5d444e283 (.failContra10 2 2 6 0x590247185))),
    (.triStar 8 1 (.failExc10 2 0 6 0x59444e283 (.failContra10 2 2 6 0x550247185)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c16` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c16_ok :
    ∃ ts, checkModelList modelsShard5_c16 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c16_g0_ok) certsShard5_c16_g1_ok) certsShard5_c16_g2_ok) certsShard5_c16_g3_ok) certsShard5_c16_g4_ok) certsShard5_c16_g5_ok) certsShard5_c16_g6_ok) certsShard5_c16_g7_ok

private theorem certsShard5_c17_g0_ok :
    ∃ ts, checkModelList modelsShard5_c17_g0 ts = true :=
  ⟨[
    (.triStar 3 2 (.triStar 5 2 (.failExc10 2 0 6 0x51238c288 (.failContra10 2 1 6 0x5533cd2c4)))),
    (.triStar 7 2 (.triStar 8 0 (.failExc10 2 0 6 0x5902c9203 (.failContra10 2 1 7 0x154d238d305)))),
    (.triStar 6 1 (.failExc10 2 0 6 0x5d12891c3 (.failContra10 2 2 6 0x59340d205))),
    (.triStar 9 0 (.failExc10 2 0 6 0x5d12891c3 (.failContra10 2 1 6 0x5523cc2c6)))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g1_ok :
    ∃ ts, checkModelList modelsShard5_c17_g1 ts = true :=
  ⟨[
    (.triStar 11 1 (.failExc10 2 0 6 0x59240c247 (.failContra10 2 1 6 0x4cd288143))),
    (.triStar 3 0 (.triStar 11 2 (.failExc10 2 0 6 0x59344e283 (.failContra10 2 1 6 0x5123cd144)))),
    (.triStar 10 2 (.failExc10 2 0 6 0x59344e243 (.failContra10 2 1 6 0x5123cd304))),
    (.triStar 3 0 (.triStar 10 1 (.failExc10 2 0 6 0x59244d303 (.failContra10 2 1 6 0x5133ce144))))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g2_ok :
    ∃ ts, checkModelList modelsShard5_c17_g2 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x59130b283 (.failContra10 2 1 6 0x5133ce144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x59130b243 (.failContra10 2 1 6 0x5133ce144))),
    (.triStar 8 0 (.failExc10 2 0 6 0x59130b243 (.failContra10 2 1 6 0x5133ce144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x59130b243 (.failContra10 2 1 6 0x5133ce144)))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g3_ok :
    ∃ ts, checkModelList modelsShard5_c17_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x59130b243 (.failContra10 2 1 6 0x5133ce144))),
    (.triStar 10 1 (.failExc10 2 0 6 0x59344e303 (.failContra10 2 1 6 0x50f2c9144))),
    (.triStar 5 2 (.triStar 9 1 (.failExc10 2 0 6 0x59344e303 (.failContra10 2 1 6 0x5123cd2c4)))),
    (.triStar 9 1 (.failExc10 2 0 6 0x59344e303 (.failContra10 2 1 6 0x50f2c8144)))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g4_ok :
    ∃ ts, checkModelList modelsShard5_c17_g4 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x59344e303 (.failContra10 2 1 6 0x50f2c8144))),
    (.triStar 9 1 (.failExc10 2 0 6 0x59344e303 (.failContra10 2 1 6 0x50f2c8144))),
    (.triStar 3 2 (.failExc10 2 0 6 0x59244d30a (.failContra10 2 1 6 0x50f2c9144))),
    (.triStar 5 2 (.failExc10 2 0 6 0x59130a243 (.failContra10 2 1 6 0x5123cd2c4)))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g5_ok :
    ∃ ts, checkModelList modelsShard5_c17_g5 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x59130a243 (.failContra10 2 1 6 0x50f2c8144)),
    (.failExc10 2 0 6 0x59130a243 (.failContra10 2 1 6 0x50f2c8144)),
    (.failExc10 2 0 6 0x59130a243 (.failContra10 2 1 6 0x50f2c8144)),
    (.triStar 11 2 (.failExc10 2 0 6 0x4d130a243 (.failContra10 2 1 6 0x5523cd204)))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g6_ok :
    ∃ ts, checkModelList modelsShard5_c17_g6 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 0 6 0x59244d289 (.failContra10 2 1 6 0x50f2c8103))),
    (.triStar 5 2 (.failExc10 2 0 6 0x59130a203 (.failContra10 2 1 6 0x5133ce2c4))),
    (.triStar 5 2 (.failExc10 2 0 6 0x59130a203 (.failContra10 2 1 6 0x5133ce2c4))),
    (.triStar 5 2 (.failExc10 2 0 6 0x59130a203 (.failContra10 2 1 6 0x5133ce2c4)))
  ], by decide +kernel⟩

private theorem certsShard5_c17_g7_ok :
    ∃ ts, checkModelList modelsShard5_c17_g7 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 2 0 6 0x59130a203 (.failContra10 2 1 6 0x5133ce2c4))),
    (.triStar 8 0 (.failExc10 2 0 6 0x51130a203 (.failContra10 2 1 6 0x4d238d2c4))),
    (.triStar 12 1 (.triStar 9 2 (.failExc10 2 0 6 0x59244d288 (.failContra10 2 1 6 0x5133ce2c3)))),
    (.failExc10 2 0 6 0x59130a203 (.failContra10 2 1 6 0x50f2c7144))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c17` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c17_ok :
    ∃ ts, checkModelList modelsShard5_c17 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c17_g0_ok) certsShard5_c17_g1_ok) certsShard5_c17_g2_ok) certsShard5_c17_g3_ok) certsShard5_c17_g4_ok) certsShard5_c17_g5_ok) certsShard5_c17_g6_ok) certsShard5_c17_g7_ok

end ClassicalSchur.TriangleRamseyFour62
