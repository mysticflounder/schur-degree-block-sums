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
# Mode-1 refutation certificates, shard 4, part 2 (chunks 4 to 6, 96 models, 283 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c4_g0_ok :
    ∃ ts, checkModelList modelsShard4_c4_g0 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 1 6 0x54f247183 (.failContra10 2 2 6 0x59130a144)),
    (.triStar 3 1 (.triStar 8 1 (.failExc10 2 0 6 0x4d238d144 (.failContra10 2 2 6 0x55440f30b)))),
    (.triStar 4 2 (.triStar 8 1 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x59440f30b))))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g1_ok :
    ∃ ts, checkModelList modelsShard4_c4_g1 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d240d2c6 (.failContra10 2 1 6 0x5543ce243)))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x55440f30b)))),
    (.triStar 6 0 (.failExc10 2 1 6 0x5133ce248 (.failContra10 2 2 6 0x5954502ca))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248)))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g2_ok :
    ∃ ts, checkModelList modelsShard4_c4_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d240d287 (.failContra10 2 1 6 0x50e2c9183))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce247))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d238d103 (.failContra10 2 1 6 0x50f2481c6)))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g3_ok :
    ∃ ts, checkModelList modelsShard4_c4_g3 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 0 6 0x4d238d144 (.failContra10 2 1 6 0x50f2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 1 6 0x50f2481c6))),
    (.failExc10 3 0 6 0x4cf34a202 (.failContra10 3 1 6 0x48e2c91c4)),
    (.triStar 6 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55344f34c)))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g4_ok :
    ∃ ts, checkModelList modelsShard4_c4_g4 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55344f34c))),
    (.triStar 6 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55344f34c))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55344f34c))),
    (.triStar 3 2 (.failExc10 5 0 6 0x51034b242 (.failContra10 5 1 6 0x55244e204)))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g5_ok :
    ∃ ts, checkModelList modelsShard4_c4_g5 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55344f34c))),
    (.triStar 8 1 (.triStar 11 1 (.failExc10 2 0 6 0x4d23ce307 (.failContra10 2 2 6 0x554450144)))),
    (.failExc10 3 0 6 0x48e34a202 (.failContra10 3 1 6 0x4cf2c91c4)),
    (.triStar 2 2 (.failExc10 4 0 6 0x55344f2c8 (.failContra10 4 1 6 0x48e30a143)))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g6_ok :
    ∃ ts, checkModelList modelsShard4_c4_g6 ts = true :=
  ⟨[
    (.triStar 11 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 11 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 11 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 11 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55445034c)))
  ], by decide +kernel⟩

private theorem certsShard4_c4_g7_ok :
    ∃ ts, checkModelList modelsShard4_c4_g7 ts = true :=
  ⟨[
    (.triStar 11 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 11 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 11 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 11 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55445034c)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c4` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c4_ok :
    ∃ ts, checkModelList modelsShard4_c4 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c4_g0_ok) certsShard4_c4_g1_ok) certsShard4_c4_g2_ok) certsShard4_c4_g3_ok) certsShard4_c4_g4_ok) certsShard4_c4_g5_ok) certsShard4_c4_g6_ok) certsShard4_c4_g7_ok

private theorem certsShard4_c5_g0_ok :
    ∃ ts, checkModelList modelsShard4_c5_g0 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48e34c247 (.failContra10 2 1 6 0x4cf288183)),
    (.triStar 7 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c))),
    (.triStar 7 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c))),
    (.triStar 7 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c)))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g1_ok :
    ∃ ts, checkModelList modelsShard4_c5_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c))),
    (.failExc10 3 0 6 0x4cf3491c2 (.failContra10 3 1 6 0x48e30a204)),
    (.triStar 6 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x51340f34c))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x51340f34c)))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g2_ok :
    ∃ ts, checkModelList modelsShard4_c5_g2 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55340f34c))),
    (.triStar 10 1 (.triStar 11 1 (.failExc10 2 0 6 0x4d23ce349 (.failContra10 2 2 6 0x554450144)))),
    (.triStar 8 2 (.triStar 12 1 (.failExc10 2 1 6 0x4d23ce289 (.failContra10 2 2 6 0x55445034b)))),
    (.triStar 7 0 (.triStar 10 1 (.failExc10 2 1 6 0x4d23ce288 (.failContra10 2 2 6 0x55445034b))))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g3_ok :
    ∃ ts, checkModelList modelsShard4_c5_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 12 1 (.failExc10 2 1 6 0x4d23ce248 (.failContra10 2 2 6 0x55445034b)))),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g4_ok :
    ∃ ts, checkModelList modelsShard4_c5_g4 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48e34b247 (.failContra10 2 1 6 0x4cf308183)),
    (.triStar 12 1 (.triStar 3 0 (.failExc10 2 1 6 0x4d23ce289 (.failContra10 2 2 6 0x55445034b)))),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g5_ok :
    ∃ ts, checkModelList modelsShard4_c5_g5 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.triStar 10 1 (.triStar 11 2 (.failExc10 2 0 6 0x4d23ce347 (.failContra10 2 2 6 0x554450144)))),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g6_ok :
    ∃ ts, checkModelList modelsShard4_c5_g6 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 13 2 (.failExc10 2 0 6 0x4d23ce2c8 (.failContra10 2 2 6 0x554450144)))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d244e306 (.failContra10 2 1 6 0x50f2ca203))),
    (.triStar 2 2 (.failExc10 3 0 6 0x51240e288 (.failContra10 3 1 6 0x4cf2c91c4))),
    (.triStar 10 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c)))
  ], by decide +kernel⟩

private theorem certsShard4_c5_g7_ok :
    ∃ ts, checkModelList modelsShard4_c5_g7 ts = true :=
  ⟨[
    (.triStar 10 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c))),
    (.triStar 8 2 (.failExc10 3 0 6 0x51240e302 (.failContra10 3 1 6 0x4cf2891c4))),
    (.triStar 9 1 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x51340f34c))),
    (.triStar 9 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x51340f34c)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c5` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c5_ok :
    ∃ ts, checkModelList modelsShard4_c5 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c5_g0_ok) certsShard4_c5_g1_ok) certsShard4_c5_g2_ok) certsShard4_c5_g3_ok) certsShard4_c5_g4_ok) certsShard4_c5_g5_ok) certsShard4_c5_g6_ok) certsShard4_c5_g7_ok

private theorem certsShard4_c6_g0_ok :
    ∃ ts, checkModelList modelsShard4_c6_g0 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x51340f34c))),
    (.triStar 9 1 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55340f34c))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d240e307 (.failContra10 2 1 6 0x50f288183))),
    (.triStar 6 0 (.failExc10 2 1 6 0x4d23ce289 (.failContra10 2 2 6 0x55445030b)))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g1_ok :
    ∃ ts, checkModelList modelsShard4_c6_g1 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 9 2 (.failExc10 2 1 6 0x4d23ce288 (.failContra10 2 2 6 0x55445030b)))),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g2_ok :
    ∃ ts, checkModelList modelsShard4_c6_g2 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.triStar 5 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d240e2c7 (.failContra10 2 2 6 0x55444f344)))),
    (.triStar 3 0 (.failExc10 4 0 6 0x48e34c288 (.failContra10 4 1 6 0x55344f1c5))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d23ce143 (.failContra10 2 2 6 0x55445030b))))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g3_ok :
    ∃ ts, checkModelList modelsShard4_c6_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 1 6 0x48e2ca248 (.failContra10 2 2 6 0x55445034c))),
    (.triStar 5 2 (.failExc10 3 0 6 0x4cf3091c2 (.failContra10 3 1 6 0x51240e288))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 2 6 0x55345034c))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23ce309 (.failContra10 2 1 6 0x510288183)))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g4_ok :
    ∃ ts, checkModelList modelsShard4_c6_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 9 2 (.failExc10 2 1 6 0x4d23ce288 (.failContra10 2 2 6 0x55445034c)))),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.failExc10 2 0 6 0x48e30b247 (.failContra10 2 1 6 0x4d0288183)),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g5_ok :
    ∃ ts, checkModelList modelsShard4_c6_g5 ts = true :=
  ⟨[
    (.triStar 11 0 (.failExc10 2 0 6 0x48e30b206 (.failContra10 2 1 6 0x51340f243))),
    (.triStar 3 0 (.triStar 12 1 (.failExc10 2 1 6 0x4d23ce289 (.failContra10 2 2 6 0x55445034b)))),
    (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x4cf289207)),
    (.triStar 12 1 (.triStar 9 2 (.failExc10 2 1 6 0x4d23ce288 (.failContra10 2 2 6 0x55445034b))))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g6_ok :
    ∃ ts, checkModelList modelsShard4_c6_g6 ts = true :=
  ⟨[
    (.triStar 5 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x51340f248))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48e185103 (.failContra10 2 1 6 0x51340f248))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d23ce103 (.failContra10 2 1 6 0x5102481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d23ce144 (.failContra10 2 1 6 0x5102481c6)))
  ], by decide +kernel⟩

private theorem certsShard4_c6_g7_ok :
    ∃ ts, checkModelList modelsShard4_c6_g7 ts = true :=
  ⟨[
    (.triStar 12 1 (.failExc10 3 0 6 0x48f34a202 (.failContra10 3 2 6 0x513450185))),
    (.triStar 12 1 (.failExc10 3 1 6 0x48f2c91c4 (.failContra10 3 2 6 0x513450185))),
    (.triStar 12 1 (.failExc10 3 0 6 0x48f38a202 (.failContra10 3 2 6 0x513450185))),
    (.triStar 11 1 (.failExc10 2 1 6 0x48f2ca248 (.failContra10 2 2 6 0x51345038c)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c6` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c6_ok :
    ∃ ts, checkModelList modelsShard4_c6 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c6_g0_ok) certsShard4_c6_g1_ok) certsShard4_c6_g2_ok) certsShard4_c6_g3_ok) certsShard4_c6_g4_ok) certsShard4_c6_g5_ok) certsShard4_c6_g6_ok) certsShard4_c6_g7_ok

end ClassicalSchur.TriangleRamseyFour62
