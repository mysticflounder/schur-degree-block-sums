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
# Mode-1 refutation certificates, shard 3, part 21 (chunks 46 to 47, 64 models, 225 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c46_g0_ok :
    ∃ ts, checkModelList modelsShard3_c46_g0 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.triStar 9 1 (.failExc10 2 1 6 0x59538d183 (.failContra10 2 2 6 0x617450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g1_ok :
    ∃ ts, checkModelList modelsShard3_c46_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 7 1 (.triStar 10 0 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x59438c203))))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g2_ok :
    ∃ ts, checkModelList modelsShard3_c46_g2 ts = true :=
  ⟨[
    (.triStar 4 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 7 1 (.triStar 8 2 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x55438d143)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g3_ok :
    ∃ ts, checkModelList modelsShard3_c46_g3 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x55434c205)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x51344e206 (.failContra10 2 1 6 0x54c2891c3))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g4_ok :
    ∃ ts, checkModelList modelsShard3_c46_g4 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 9 1 (.triStar 6 0 (.failExc10 2 1 6 0x59538c203 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 4 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g5_ok :
    ∃ ts, checkModelList modelsShard3_c46_g5 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 2 2 (.triStar 8 2 (.failExc10 4 0 6 0x61540e247 (.failContra10 4 1 6 0x5d644c183)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 6 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g6_ok :
    ∃ ts, checkModelList modelsShard3_c46_g6 ts = true :=
  ⟨[
    (.triStar 7 0 (.failExc10 2 1 6 0x54e206143 (.failContra10 2 2 6 0x5d644c244))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 9 1 (.triStar 4 2 (.failExc10 2 1 6 0x59538c206 (.failContra10 2 2 6 0x617450103)))),
    (.triStar 7 1 (.triStar 10 2 (.failExc10 2 0 7 0x1349438d2c8 (.failContra10 2 1 6 0x58c2891c3))))
  ], by decide +kernel⟩

private theorem certsShard3_c46_g7_ok :
    ∃ ts, checkModelList modelsShard3_c46_g7 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 2 0 (.failExc10 4 0 6 0x5d540e247 (.failContra10 4 1 6 0x4d230b185)))),
    (.triStar 4 2 (.failExc10 3 0 6 0x58f287142 (.failContra10 3 1 6 0x55238b206))),
    (.triStar 2 2 (.triStar 2 0 (.failExc10 3 0 6 0x59544e205 (.failContra10 3 1 6 0x51230b289)))),
    (.triStar 6 1 (.triStar 10 0 (.failExc10 2 0 6 0x4d23cb285 (.failContra10 2 1 6 0x55438d203))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c46` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c46_ok :
    ∃ ts, checkModelList modelsShard3_c46 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c46_g0_ok) certsShard3_c46_g1_ok) certsShard3_c46_g2_ok) certsShard3_c46_g3_ok) certsShard3_c46_g4_ok) certsShard3_c46_g5_ok) certsShard3_c46_g6_ok) certsShard3_c46_g7_ok

private theorem certsShard3_c47_g0_ok :
    ∃ ts, checkModelList modelsShard3_c47_g0 ts = true :=
  ⟨[
    (.triStar 9 1 (.triStar 7 1 (.triStar 3 0 (.failExc10 2 0 6 0x51334c103 (.failContra10 2 2 7 0x1759540f38a))))),
    (.triStar 9 1 (.triStar 6 1 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x51334c103 (.failContra10 2 2 7 0x1655140f38a)))))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23cb285 (.failContra10 2 1 6 0x59438c206)))),
    (.triStar 8 0 (.failExc10 2 1 6 0x54c2891c3 (.failContra10 2 2 6 0x5d63cd184)))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g1_ok :
    ∃ ts, checkModelList modelsShard3_c47_g1 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 2 0 (.failExc10 3 0 6 0x5d540e247 (.failContra10 3 1 6 0x51334c185)))),
    (.triStar 7 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23cb285 (.failContra10 2 1 6 0x55438c206)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x51344e205 (.failContra10 2 1 6 0x54c2891c3))),
    (.triStar 6 1 (.triStar 9 1 (.triStar 5 0 (.failExc10 2 0 6 0x51334b103 (.failContra10 2 2 7 0x1755645038a)))))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g2_ok :
    ∃ ts, checkModelList modelsShard3_c47_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cb285 (.failContra10 2 1 6 0x55438c206)))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 2 0 6 0x51344e205 (.failContra10 2 1 6 0x59534c289)))),
    (.triStar 4 2 (.triStar 8 2 (.failExc10 2 0 6 0x4d240e247 (.failContra10 2 1 6 0x59544d143)))),
    (.triStar 6 0 (.triStar 4 2 (.triStar 7 0 (.failExc10 2 1 7 0x144d234c2c8 (.failContra10 2 2 6 0x61644f289)))))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g3_ok :
    ∃ ts, checkModelList modelsShard3_c47_g3 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 0 (.triStar 6 2 (.failExc10 2 1 7 0x1549438d2c8 (.failContra10 2 2 6 0x61644f289))))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207)))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g4_ok :
    ∃ ts, checkModelList modelsShard3_c47_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55338c207))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cb247 (.failContra10 2 1 6 0x54d288183))),
    (.triStar 6 0 (.triStar 4 2 (.failExc10 2 1 7 0x1349538c2c8 (.failContra10 2 2 6 0x61644f289)))),
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55438d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g5_ok :
    ∃ ts, checkModelList modelsShard3_c47_g5 ts = true :=
  ⟨[
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55438d207))),
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55438d207))),
    (.triStar 10 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 6 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d23cb247 (.failContra10 2 1 6 0x55434c283))))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g6_ok :
    ∃ ts, checkModelList modelsShard3_c47_g6 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x55334c207))),
    (.triStar 10 1 (.failExc10 2 1 6 0x54d287183 (.failContra10 2 2 6 0x617450144)))
  ], by decide +kernel⟩

private theorem certsShard3_c47_g7_ok :
    ∃ ts, checkModelList modelsShard3_c47_g7 ts = true :=
  ⟨[
    (.triStar 5 1 (.triStar 10 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 7 2 (.triStar 5 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 7 1 (.triStar 7 2 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x55438d206)))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb246 (.failContra10 2 1 6 0x50d287143)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c47` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c47_ok :
    ∃ ts, checkModelList modelsShard3_c47 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c47_g0_ok) certsShard3_c47_g1_ok) certsShard3_c47_g2_ok) certsShard3_c47_g3_ok) certsShard3_c47_g4_ok) certsShard3_c47_g5_ok) certsShard3_c47_g6_ok) certsShard3_c47_g7_ok

end ClassicalSchur.TriangleRamseyFour62
