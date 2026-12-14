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
# Mode-1 refutation certificates, shard 4, part 1 (chunks 2 to 3, 64 models, 194 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c2_g0_ok :
    ∃ ts, checkModelList modelsShard4_c2_g0 ts = true :=
  ⟨[
    (.triStar 12 2 (.failExc10 2 0 6 0x4d238d2c8 (.failContra10 2 1 6 0x50f247183))),
    (.triStar 5 1 (.triStar 10 1 (.failExc10 2 0 6 0x4d238d103 (.failContra10 2 2 6 0x59545030b)))),
    (.triStar 10 1 (.failExc10 2 0 6 0x4d238d144 (.failContra10 2 2 6 0x59545030b))),
    (.triStar 10 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x59545030b))))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g1_ok :
    ∃ ts, checkModelList modelsShard4_c2_g1 ts = true :=
  ⟨[
    (.triStar 11 0 (.failExc10 2 0 6 0x48d30b206 (.failContra10 2 1 6 0x5133ce243))),
    (.triStar 10 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x59545030b)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x48d30b206 (.failContra10 2 1 6 0x5133ce247))),
    (.triStar 5 2 (.failExc10 2 0 6 0x51344f246 (.failContra10 2 1 6 0x54e2ca203)))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g2_ok :
    ∃ ts, checkModelList modelsShard4_c2_g2 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 8 2 (.failExc10 2 1 6 0x4d238d289 (.failContra10 2 2 6 0x55440f30b)))),
    (.triStar 7 0 (.failExc10 2 1 6 0x4d238d288 (.failContra10 2 2 6 0x55440f30b))),
    (.triStar 4 0 (.triStar 7 0 (.failExc10 2 1 6 0x4d238d248 (.failContra10 2 2 6 0x55440f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g3_ok :
    ∃ ts, checkModelList modelsShard4_c2_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cd309 (.failContra10 2 1 6 0x50e2c8183))),
    (.triStar 7 0 (.triStar 10 2 (.failExc10 2 1 6 0x4d238d248 (.failContra10 2 2 6 0x55440f30b))))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g4_ok :
    ∃ ts, checkModelList modelsShard4_c2_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 0 (.failExc10 2 1 6 0x4d238d289 (.failContra10 2 2 6 0x55440f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g5_ok :
    ∃ ts, checkModelList modelsShard4_c2_g5 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 2 0 (.triStar 9 1 (.failExc10 3 0 6 0x55244d2c7 (.failContra10 3 1 6 0x5133ce284)))),
    (.triStar 7 0 (.triStar 9 2 (.failExc10 2 1 6 0x4d238d288 (.failContra10 2 2 6 0x55440f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g6_ok :
    ∃ ts, checkModelList modelsShard4_c2_g6 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d23cd308 (.failContra10 2 1 6 0x50e2c9183))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c2_g7_ok :
    ∃ ts, checkModelList modelsShard4_c2_g7 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 9 1 (.triStar 11 1 (.failExc10 2 0 6 0x5123cd308 (.failContra10 2 2 6 0x595450144)))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d238d144 (.failContra10 2 2 6 0x59440f30b)))),
    (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x55440f30b))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c2` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c2_ok :
    ∃ ts, checkModelList modelsShard4_c2 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c2_g0_ok) certsShard4_c2_g1_ok) certsShard4_c2_g2_ok) certsShard4_c2_g3_ok) certsShard4_c2_g4_ok) certsShard4_c2_g5_ok) certsShard4_c2_g6_ok) certsShard4_c2_g7_ok

private theorem certsShard4_c3_g0_ok :
    ∃ ts, checkModelList modelsShard4_c3_g0 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x4d23cd308 (.failContra10 2 1 6 0x50e2c91c5))),
    (.triStar 9 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d244d2c6 (.failContra10 2 1 6 0x5543ce288)))),
    (.triStar 7 0 (.triStar 11 1 (.failExc10 2 1 6 0x5123cd248 (.failContra10 2 2 6 0x59545030a)))),
    (.triStar 11 1 (.failExc10 3 0 6 0x4d238d30a (.failContra10 3 1 6 0x50f2c81c4)))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g1_ok :
    ∃ ts, checkModelList modelsShard4_c3_g1 ts = true :=
  ⟨[
    (.triStar 7 2 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248))),
    (.triStar 10 2 (.failExc10 2 0 6 0x4d238d307 (.failContra10 2 1 6 0x50f2c8183)))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g2_ok :
    ∃ ts, checkModelList modelsShard4_c3_g2 ts = true :=
  ⟨[
    (.triStar 7 0 (.failExc10 3 0 6 0x48d30a202 (.failContra10 3 1 6 0x5133ce2c4))),
    (.triStar 8 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce247))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce207)))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g3_ok :
    ∃ ts, checkModelList modelsShard4_c3_g3 ts = true :=
  ⟨[
    (.triStar 12 2 (.failExc10 2 0 6 0x4d238d288 (.failContra10 2 1 6 0x50f2c7183))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 1 6 0x50f2481c6))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x5133ce248)))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g4_ok :
    ∃ ts, checkModelList modelsShard4_c3_g4 ts = true :=
  ⟨[
    (.triStar 11 1 (.failExc10 2 0 6 0x5133ce30a (.failContra10 2 2 6 0x595450144))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 1 6 0x50f2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 1 6 0x50f2481c6))),
    (.triStar 3 0 (.triStar 10 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c))))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g5_ok :
    ∃ ts, checkModelList modelsShard4_c3_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 9 1 (.triStar 3 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x51340e247 (.failContra10 2 1 6 0x54f288183))),
    (.triStar 8 2 (.failExc10 3 0 6 0x55240d2c2 (.failContra10 3 1 6 0x50f2891c4)))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g6_ok :
    ∃ ts, checkModelList modelsShard4_c3_g6 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 9 1 (.failExc10 2 1 6 0x4d238d288 (.failContra10 2 2 6 0x55440f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c3_g7_ok :
    ∃ ts, checkModelList modelsShard4_c3_g7 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x4d240d2c7 (.failContra10 2 1 6 0x50f288183))),
    (.triStar 4 0 (.triStar 9 1 (.failExc10 2 1 6 0x4d238d248 (.failContra10 2 2 6 0x55440f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c3` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c3_ok :
    ∃ ts, checkModelList modelsShard4_c3 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c3_g0_ok) certsShard4_c3_g1_ok) certsShard4_c3_g2_ok) certsShard4_c3_g3_ok) certsShard4_c3_g4_ok) certsShard4_c3_g5_ok) certsShard4_c3_g6_ok) certsShard4_c3_g7_ok

end ClassicalSchur.TriangleRamseyFour62
