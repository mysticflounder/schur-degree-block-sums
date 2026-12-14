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
# Mode-1 refutation certificates, shard 4, part 0 (chunks 0 to 1, 64 models, 197 `HTree` nodes)

Each theorem `certsShard4_cK_ok` checks the models of `modelsShard4_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard4_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard4_c0_g0_ok :
    ∃ ts, checkModelList modelsShard4_c0_g0 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 9 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 9 1 (.triStar 5 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 9 1 (.triStar 5 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 5 0 (.triStar 9 1 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1651344f38c))))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g1_ok :
    ∃ ts, checkModelList modelsShard4_c0_g1 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 4 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 4 0 (.triStar 11 1 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551345038c)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cd307 (.failContra10 2 1 6 0x50e288183))),
    (.triStar 6 0 (.triStar 9 2 (.failExc10 2 1 6 0x4d238d288 (.failContra10 2 2 6 0x59444f30b))))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g2_ok :
    ∃ ts, checkModelList modelsShard4_c0_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x4d238d248 (.failContra10 2 2 6 0x59444f30b)))),
    (.triStar 6 0 (.failExc10 2 1 6 0x4d238d289 (.failContra10 2 2 6 0x59444f30b))),
    (.triStar 6 0 (.triStar 9 2 (.failExc10 2 1 6 0x4d238d288 (.failContra10 2 2 6 0x59444f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g3_ok :
    ∃ ts, checkModelList modelsShard4_c0_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 8 1 (.triStar 12 1 (.failExc10 2 0 6 0x4d23cd2c7 (.failContra10 2 2 6 0x595450144))))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g4_ok :
    ∃ ts, checkModelList modelsShard4_c0_g4 ts = true :=
  ⟨[
    (.triStar 8 2 (.triStar 6 0 (.failExc10 2 1 6 0x4d238d289 (.failContra10 2 2 6 0x59444f30b)))),
    (.triStar 4 0 (.triStar 6 0 (.failExc10 2 1 6 0x4d238d248 (.failContra10 2 2 6 0x59444f30b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g5_ok :
    ∃ ts, checkModelList modelsShard4_c0_g5 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cd2c7 (.failContra10 2 1 6 0x50e308183))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g6_ok :
    ∃ ts, checkModelList modelsShard4_c0_g6 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 7 1 (.triStar 3 0 (.failExc10 4 0 6 0x59240d308 (.failContra10 4 1 6 0x55344e1c5)))),
    (.triStar 5 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d238d103 (.failContra10 2 2 6 0x59444f30b))))
  ], by decide +kernel⟩

private theorem certsShard4_c0_g7_ok :
    ∃ ts, checkModelList modelsShard4_c0_g7 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d238d144 (.failContra10 2 2 6 0x59444f30b)))),
    (.triStar 4 2 (.triStar 5 0 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x59444f30b)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cd2c6 (.failContra10 2 1 6 0x50e3091c3))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d238d143 (.failContra10 2 2 6 0x59444f30b))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c0` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c0_ok :
    ∃ ts, checkModelList modelsShard4_c0 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c0_g0_ok) certsShard4_c0_g1_ok) certsShard4_c0_g2_ok) certsShard4_c0_g3_ok) certsShard4_c0_g4_ok) certsShard4_c0_g5_ok) certsShard4_c0_g6_ok) certsShard4_c0_g7_ok

private theorem certsShard4_c1_g0_ok :
    ∃ ts, checkModelList modelsShard4_c1_g0 ts = true :=
  ⟨[
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cd2c6 (.failContra10 2 1 6 0x50e3091c5))),
    (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c))))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g1_ok :
    ∃ ts, checkModelList modelsShard4_c1_g1 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 8 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 4 0 (.triStar 3 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x144d644f38c)))),
    (.triStar 7 1 (.triStar 3 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x154d440f38c)))),
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551340f38c))))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g2_ok :
    ∃ ts, checkModelList modelsShard4_c1_g2 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x48d185103 (.failContra10 2 2 7 0x1551344f38c)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d238d309 (.failContra10 2 1 6 0x50f288183))),
    (.triStar 3 1 (.failExc10 4 0 6 0x5123cd202 (.failContra10 4 1 6 0x4ce2ca143)))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g3_ok :
    ∃ ts, checkModelList modelsShard4_c1_g3 ts = true :=
  ⟨[
    (.failExc10 3 0 6 0x48d30b202 (.failContra10 3 1 6 0x50f2891c4)),
    (.failExc10 3 0 6 0x48d30b242 (.failContra10 3 1 6 0x50f2881c4)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 8 2 (.triStar 10 1 (.failExc10 2 1 6 0x4d238d289 (.failContra10 2 2 6 0x59545030b))))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g4_ok :
    ∃ ts, checkModelList modelsShard4_c1_g4 ts = true :=
  ⟨[
    (.triStar 7 0 (.triStar 10 1 (.failExc10 2 1 6 0x4d238d288 (.failContra10 2 2 6 0x59545030b)))),
    (.triStar 4 0 (.triStar 10 1 (.failExc10 2 1 6 0x4d238d248 (.failContra10 2 2 6 0x59545030b)))),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g5_ok :
    ∃ ts, checkModelList modelsShard4_c1_g5 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 3 0 (.failExc10 2 0 6 0x48d30b247 (.failContra10 2 1 6 0x5133ce206))),
    (.triStar 10 1 (.triStar 3 0 (.failExc10 2 1 6 0x4d238d289 (.failContra10 2 2 6 0x59545030b))))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g6_ok :
    ∃ ts, checkModelList modelsShard4_c1_g6 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.triStar 11 2 (.failExc10 2 0 6 0x4d238d307 (.failContra10 2 1 6 0x50f248183)))
  ], by decide +kernel⟩

private theorem certsShard4_c1_g7_ok :
    ∃ ts, checkModelList modelsShard4_c1_g7 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207)),
    (.failExc10 2 0 6 0x48d185103 (.failContra10 2 1 6 0x4ce289207))
  ], by decide +kernel⟩

/-- Every model of `modelsShard4_c1` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard4_c1_ok :
    ∃ ts, checkModelList modelsShard4_c1 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard4_c1_g0_ok) certsShard4_c1_g1_ok) certsShard4_c1_g2_ok) certsShard4_c1_g3_ok) certsShard4_c1_g4_ok) certsShard4_c1_g5_ok) certsShard4_c1_g6_ok) certsShard4_c1_g7_ok

end ClassicalSchur.TriangleRamseyFour62
