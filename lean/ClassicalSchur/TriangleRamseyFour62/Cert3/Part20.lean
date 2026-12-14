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
# Mode-1 refutation certificates, shard 3, part 20 (chunks 44 to 45, 64 models, 216 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c44_g0_ok :
    ∃ ts, checkModelList modelsShard3_c44_g0 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g1_ok :
    ∃ ts, checkModelList modelsShard3_c44_g1 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 3 2 (.triStar 10 2 (.failExc10 2 1 6 0x54e247183 (.erase10 2 0 12 18 1 7 0x1448f30b288 (.failExc10 3 0 6 0x55230e2c9 (.failContra10 3 1 6 0x58d288102))))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g2_ok :
    ∃ ts, checkModelList modelsShard3_c44_g2 ts = true :=
  ⟨[
    (.triStar 10 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x55438c243)))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g3_ok :
    ∃ ts, checkModelList modelsShard3_c44_g3 ts = true :=
  ⟨[
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x50e247143))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x55438c247)))),
    (.triStar 10 0 (.triStar 5 2 (.failExc10 2 0 6 0x51344e246 (.failContra10 2 1 6 0x59534c203))))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g4_ok :
    ∃ ts, checkModelList modelsShard3_c44_g4 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 7 0 (.triStar 3 1 (.failExc10 2 1 6 0x51234b248 (.failContra10 2 2 7 0x1655740f38a))))),
    (.triStar 4 0 (.triStar 9 2 (.failExc10 3 0 6 0x5933cc282 (.failContra10 3 1 6 0x55438d207)))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248)))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g5_ok :
    ∃ ts, checkModelList modelsShard3_c44_g5 ts = true :=
  ⟨[
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 1 6 0x59538d206)))),
    (.triStar 10 1 (.triStar 9 2 (.failExc10 3 0 6 0x5923cb202 (.failContra10 3 1 6 0x55338c1c4))))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g6_ok :
    ∃ ts, checkModelList modelsShard3_c44_g6 ts = true :=
  ⟨[
    (.triStar 8 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

private theorem certsShard3_c44_g7_ok :
    ∃ ts, checkModelList modelsShard3_c44_g7 ts = true :=
  ⟨[
    (.triStar 8 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247))),
    (.triStar 8 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d23cb287 (.failContra10 2 1 6 0x59538c183)))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c44` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c44_ok :
    ∃ ts, checkModelList modelsShard3_c44 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c44_g0_ok) certsShard3_c44_g1_ok) certsShard3_c44_g2_ok) certsShard3_c44_g3_ok) certsShard3_c44_g4_ok) certsShard3_c44_g5_ok) certsShard3_c44_g6_ok) certsShard3_c44_g7_ok

private theorem certsShard3_c45_g0_ok :
    ∃ ts, checkModelList modelsShard3_c45_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 3 0 (.triStar 9 1 (.failExc10 2 1 6 0x59538d1c6 (.failContra10 2 2 6 0x617450144))))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g1_ok :
    ∃ ts, checkModelList modelsShard3_c45_g1 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x55434c1c3))))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g2_ok :
    ∃ ts, checkModelList modelsShard3_c45_g2 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g3_ok :
    ∃ ts, checkModelList modelsShard3_c45_g3 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x55438d1c5)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 8 1 (.triStar 9 1 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 2 6 0x617450103)))),
    (.triStar 9 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d244e2c6 (.failContra10 2 1 6 0x58c289203))))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g4_ok :
    ∃ ts, checkModelList modelsShard3_c45_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x51234b248 (.failContra10 2 2 7 0x1655740f38a))))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c207))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248)))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g5_ok :
    ∃ ts, checkModelList modelsShard3_c45_g5 ts = true :=
  ⟨[
    (.triStar 3 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c248))),
    (.triStar 7 1 (.triStar 9 2 (.failExc10 2 0 7 0x155123cd2ca (.failContra10 2 1 6 0x58e207183)))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d230b103 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g6_ok :
    ∃ ts, checkModelList modelsShard3_c45_g6 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x4d230b144 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 10 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x59538c203)))),
    (.triStar 4 1 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c45_g7_ok :
    ∃ ts, checkModelList modelsShard3_c45_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d230b143 (.failContra10 2 1 6 0x50d2481c6))),
    (.triStar 5 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cb286 (.failContra10 2 1 6 0x59538c207)))),
    (.triStar 9 2 (.triStar 5 2 (.failExc10 2 0 6 0x51344e206 (.failContra10 2 1 6 0x59534c283)))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48b185103 (.failContra10 2 1 6 0x51334c247)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c45` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c45_ok :
    ∃ ts, checkModelList modelsShard3_c45 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c45_g0_ok) certsShard3_c45_g1_ok) certsShard3_c45_g2_ok) certsShard3_c45_g3_ok) certsShard3_c45_g4_ok) certsShard3_c45_g5_ok) certsShard3_c45_g6_ok) certsShard3_c45_g7_ok

end ClassicalSchur.TriangleRamseyFour62
