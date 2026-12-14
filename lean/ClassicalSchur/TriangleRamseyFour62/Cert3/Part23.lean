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
# Mode-1 refutation certificates, shard 3, part 23 (chunks 50 to 51, 64 models, 227 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c50_g0_ok :
    ∃ ts, checkModelList modelsShard3_c50_g0 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 6 2 (.failExc10 2 1 6 0x59538c285 (.failContra10 2 2 6 0x617450103)))),
    (.triStar 4 0 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 4 0 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 6 1 (.triStar 10 2 (.failExc10 2 0 6 0x4d23cb245 (.failContra10 2 1 6 0x55438d183))))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g1_ok :
    ∃ ts, checkModelList modelsShard3_c50_g1 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x51334c103 (.failContra10 2 1 6 0x54e207185))),
    (.triStar 8 1 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cb245 (.failContra10 2 2 6 0x617450103)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d244b285 (.failContra10 2 1 6 0x54c2481c3))),
    (.triStar 6 1 (.failExc10 2 0 6 0x51334b103 (.failContra10 2 1 6 0x54e207185)))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g2_ok :
    ∃ ts, checkModelList modelsShard3_c50_g2 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d23cb245 (.failContra10 2 1 6 0x55438c284)))),
    (.triStar 7 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d244b285 (.failContra10 2 1 6 0x59534c248)))),
    (.triStar 4 0 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x61644f289))),
    (.triStar 6 0 (.failExc10 2 1 6 0x54d287143 (.failContra10 2 2 6 0x5d644c204)))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g3_ok :
    ∃ ts, checkModelList modelsShard3_c50_g3 ts = true :=
  ⟨[
    (.triStar 2 0 (.triStar 9 2 (.failExc10 3 0 6 0x5d0288182 (.failContra10 3 1 7 0x1851344d305)))),
    (.triStar 5 1 (.triStar 7 2 (.triStar 3 0 (.failExc10 2 0 7 0x144d234c2c3 (.failContra10 2 2 6 0x61644f289))))),
    (.triStar 5 1 (.triStar 7 0 (.failExc10 2 0 6 0x4d23cb244 (.failContra10 2 1 6 0x55438c285)))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 6 0x4d240b286 (.failContra10 2 1 6 0x55444d103))))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g4_ok :
    ∃ ts, checkModelList modelsShard3_c50_g4 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 10 2 (.triStar 3 1 (.failExc10 2 1 6 0x51234b248 (.failContra10 2 2 7 0x1655844f38a))))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 6 2 (.triStar 8 2 (.failExc10 3 0 6 0x5d544f247 (.failContra10 3 1 6 0x59338d102))))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g5_ok :
    ∃ ts, checkModelList modelsShard3_c50_g5 ts = true :=
  ⟨[
    (.triStar 4 0 (.triStar 6 0 (.triStar 3 1 (.failExc10 2 1 6 0x51334c248 (.failContra10 2 2 7 0x1655844f38a))))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d238b288 (.failContra10 2 1 6 0x5543cc183))))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g6_ok :
    ∃ ts, checkModelList modelsShard3_c50_g6 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 9 1 (.failExc10 2 0 6 0x51238b288 (.failContra10 2 1 6 0x54f247183))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c50_g7_ok :
    ∃ ts, checkModelList modelsShard3_c50_g7 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 5 2 (.failExc10 2 0 6 0x51344f246 (.failContra10 2 1 6 0x59534c203)))),
    (.triStar 4 0 (.triStar 6 2 (.failExc10 3 0 6 0x55238b282 (.failContra10 3 1 6 0x5943cd207)))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c50` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c50_ok :
    ∃ ts, checkModelList modelsShard3_c50 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c50_g0_ok) certsShard3_c50_g1_ok) certsShard3_c50_g2_ok) certsShard3_c50_g3_ok) certsShard3_c50_g4_ok) certsShard3_c50_g5_ok) certsShard3_c50_g6_ok) certsShard3_c50_g7_ok

private theorem certsShard3_c51_g0_ok :
    ∃ ts, checkModelList modelsShard3_c51_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 1 6 0x5953cd206 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 6 2 (.triStar 9 2 (.failExc10 3 0 6 0x55238b282 (.failContra10 3 1 6 0x5933cc1c4)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g1_ok :
    ∃ ts, checkModelList modelsShard3_c51_g1 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d238b288 (.failContra10 2 1 6 0x5953cc183)))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 1 6 0x5953cd1c6 (.failContra10 2 2 6 0x617450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g2_ok :
    ∃ ts, checkModelList modelsShard3_c51_g2 ts = true :=
  ⟨[
    (.triStar 5 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 3 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d238b288 (.failContra10 2 1 6 0x5543cd1c5)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g3_ok :
    ∃ ts, checkModelList modelsShard3_c51_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 10 0 (.failExc10 2 0 6 0x4d238b288 (.failContra10 2 1 6 0x5953cd1c5)))),
    (.triStar 3 2 (.triStar 9 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d244f2c6 (.failContra10 2 1 6 0x5d638c248))))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248)))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g4_ok :
    ∃ ts, checkModelList modelsShard3_c51_g4 ts = true :=
  ⟨[
    (.triStar 5 2 (.triStar 8 1 (.failExc10 2 0 7 0x144d238c2ca (.failContra10 2 1 6 0x58f207183)))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 9 1 (.triStar 7 0 (.failExc10 2 1 6 0x5953cc203 (.failContra10 2 2 6 0x617450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g5_ok :
    ∃ ts, checkModelList modelsShard3_c51_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 2 (.triStar 9 1 (.failExc10 2 1 6 0x5953cc207 (.failContra10 2 2 6 0x617450103)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x51344f206 (.failContra10 2 2 6 0x610287144))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g6_ok :
    ∃ ts, checkModelList modelsShard3_c51_g6 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 6 1 (.triStar 9 1 (.failExc10 2 0 6 0x4d238b287 (.failContra10 2 2 6 0x617450144)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c51_g7_ok :
    ∃ ts, checkModelList modelsShard3_c51_g7 ts = true :=
  ⟨[
    (.triStar 6 1 (.triStar 6 0 (.failExc10 2 0 6 0x4d238b287 (.failContra10 2 1 6 0x55434c205)))),
    (.triStar 4 2 (.triStar 5 2 (.failExc10 2 0 6 0x51344f206 (.failContra10 2 1 6 0x59538c247)))),
    (.triStar 5 1 (.triStar 9 0 (.triStar 10 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 2 7 0x1755640f38a))))),
    (.triStar 2 2 (.triStar 4 2 (.failExc10 3 0 6 0x5d544f205 (.failContra10 3 1 6 0x59238b247))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c51` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c51_ok :
    ∃ ts, checkModelList modelsShard3_c51 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c51_g0_ok) certsShard3_c51_g1_ok) certsShard3_c51_g2_ok) certsShard3_c51_g3_ok) certsShard3_c51_g4_ok) certsShard3_c51_g5_ok) certsShard3_c51_g6_ok) certsShard3_c51_g7_ok

end ClassicalSchur.TriangleRamseyFour62
