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
# Mode-1 refutation certificates, shard 5, part 10 (chunks 18 to 19, 44 models, 120 `HTree` nodes)

Each theorem `certsShard5_cK_ok` checks the models of `modelsShard5_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard5_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard5_c18_g0_ok :
    ∃ ts, checkModelList modelsShard5_c18_g0 ts = true :=
  ⟨[
    (.triStar 11 2 (.failExc10 2 0 6 0x51130a203 (.failContra10 2 1 6 0x5923cd1c4))),
    (.triStar 9 1 (.triStar 4 2 (.failExc10 2 0 6 0x59344e2c3 (.failContra10 2 1 6 0x5123cd305)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5912ca243 (.failContra10 2 1 6 0x5123cd305))),
    (.triStar 11 1 (.failExc10 2 0 6 0x59244d289 (.failContra10 2 1 6 0x50f308103)))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g1_ok :
    ∃ ts, checkModelList modelsShard5_c18_g1 ts = true :=
  ⟨[
    (.triStar 11 1 (.triStar 6 2 (.failExc10 2 0 7 0x154d240f34c (.failContra10 2 2 6 0x511248185)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5912ca203 (.failContra10 2 1 6 0x5133ce305))),
    (.triStar 11 1 (.triStar 3 2 (.failExc10 2 0 6 0x59244d288 (.failContra10 2 1 6 0x5133ce304)))),
    (.triStar 6 2 (.failExc10 2 0 6 0x5912ca203 (.failContra10 2 1 6 0x5123cd1c4)))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g2_ok :
    ∃ ts, checkModelList modelsShard5_c18_g2 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x5112ca203 (.failContra10 2 1 6 0x5923cd307))),
    (.failExc10 2 0 6 0x5912ca203 (.failContra10 2 1 6 0x50f307144)),
    (.triStar 10 0 (.failExc10 2 0 6 0x5912c91c3 (.failContra10 2 1 6 0x5123cd304))),
    (.triStar 8 0 (.triStar 3 2 (.failExc10 2 0 6 0x59344e2ca (.failContra10 2 1 6 0x55440f144))))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g3_ok :
    ∃ ts, checkModelList modelsShard5_c18_g3 ts = true :=
  ⟨[
    (.triStar 11 2 (.failExc10 2 0 6 0x55244e283 (.failContra10 2 1 6 0x4cf349144))),
    (.triStar 3 0 (.failExc10 2 0 6 0x55134c283 (.failContra10 2 1 6 0x4d23ce144))),
    (.triStar 10 1 (.failExc10 2 0 6 0x55244e343 (.failContra10 2 1 6 0x4cf309144))),
    (.failExc10 2 0 6 0x55134b283 (.failContra10 2 1 6 0x4cf309144))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g4_ok :
    ∃ ts, checkModelList modelsShard5_c18_g4 ts = true :=
  ⟨[
    (.triStar 10 2 (.failExc10 2 0 6 0x55134b243 (.failContra10 2 1 6 0x4d23ce304))),
    (.failExc10 2 0 6 0x55134b243 (.failContra10 2 1 6 0x4cf308144)),
    (.failExc10 2 0 6 0x55134b243 (.failContra10 2 1 6 0x4cf308144)),
    (.failExc10 2 0 6 0x55134b243 (.failContra10 2 1 6 0x4cf308144))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g5_ok :
    ∃ ts, checkModelList modelsShard5_c18_g5 ts = true :=
  ⟨[
    (.triStar 10 1 (.failExc10 2 0 6 0x55244e303 (.failContra10 2 1 6 0x4cf349144))),
    (.failExc10 2 0 6 0x55130b283 (.failContra10 2 1 6 0x4cf349144)),
    (.triStar 4 2 (.failExc10 2 0 6 0x55130b243 (.failContra10 2 1 6 0x4d23ce345))),
    (.failExc10 2 0 6 0x55130b243 (.failContra10 2 1 6 0x4cf348144))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g6_ok :
    ∃ ts, checkModelList modelsShard5_c18_g6 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x55130b243 (.failContra10 2 1 6 0x4cf348144)),
    (.failExc10 2 0 6 0x55130b243 (.failContra10 2 1 6 0x4cf348144)),
    (.triStar 3 0 (.triStar 3 2 (.failExc10 2 0 6 0x55244e30a (.failContra10 2 2 6 0x51340f1c6)))),
    (.failExc10 2 0 6 0x55130a203 (.failContra10 2 1 6 0x4cf34b144))
  ], by decide +kernel⟩

private theorem certsShard5_c18_g7_ok :
    ∃ ts, checkModelList modelsShard5_c18_g7 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x55130a203 (.failContra10 2 1 6 0x4cf34b144)),
    (.triStar 11 0 (.failExc10 2 0 6 0x55130a203 (.failContra10 2 1 6 0x4d23ce344))),
    (.triStar 3 2 (.failExc10 4 0 6 0x51034a205 (.failContra10 4 1 6 0x55344f242))),
    (.triStar 3 0 (.failExc10 2 0 6 0x55130b283 (.failContra10 2 1 6 0x51340f144)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c18` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c18_ok :
    ∃ ts, checkModelList modelsShard5_c18 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard5_c18_g0_ok) certsShard5_c18_g1_ok) certsShard5_c18_g2_ok) certsShard5_c18_g3_ok) certsShard5_c18_g4_ok) certsShard5_c18_g5_ok) certsShard5_c18_g6_ok) certsShard5_c18_g7_ok

private theorem certsShard5_c19_g0_ok :
    ∃ ts, checkModelList modelsShard5_c19_g0 ts = true :=
  ⟨[
    (.triStar 9 0 (.triStar 3 2 (.failExc10 2 0 6 0x55244e30b (.failContra10 2 1 6 0x51340f144)))),
    (.failExc10 3 0 6 0x51034b282 (.failContra10 3 1 6 0x4cf308144)),
    (.failExc10 2 0 6 0x51138c283 (.failContra10 2 1 6 0x48f349144)),
    (.failExc10 2 0 6 0x51134c283 (.failContra10 2 1 6 0x48f389144))
  ], by decide +kernel⟩

private theorem certsShard5_c19_g1_ok :
    ∃ ts, checkModelList modelsShard5_c19_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x51134b283 (.failContra10 2 2 6 0x4d240f1c6))),
    (.failExc10 2 0 6 0x51134b243 (.failContra10 2 1 6 0x48f38c144)),
    (.triStar 6 0 (.failExc10 2 0 6 0x51134b243 (.failContra10 2 2 6 0x4d240f287))),
    (.triStar 9 0 (.failExc10 2 0 6 0x51134c283 (.failContra10 2 1 6 0x4d240f144)))
  ], by decide +kernel⟩

private theorem certsShard5_c19_g2_ok :
    ∃ ts, checkModelList modelsShard5_c19_g2 ts = true :=
  ⟨[
    (.triStar 10 1 (.failExc10 2 0 6 0x51244f343 (.failContra10 2 1 6 0x4d0309144))),
    (.failExc10 2 0 6 0x4d138c283 (.failContra10 2 2 6 0x4902c81c6)),
    (.failExc10 2 0 6 0x4d138c283 (.failContra10 2 1 6 0x490349144)),
    (.failExc10 2 0 6 0x4d134c283 (.failContra10 2 1 6 0x490389144))
  ], by decide +kernel⟩

/-- Every model of `modelsShard5_c19` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard5_c19_ok :
    ∃ ts, checkModelList modelsShard5_c19 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard5_c19_g0_ok) certsShard5_c19_g1_ok) certsShard5_c19_g2_ok

end ClassicalSchur.TriangleRamseyFour62
