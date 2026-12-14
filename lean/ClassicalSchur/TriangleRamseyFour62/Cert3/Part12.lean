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
# Mode-1 refutation certificates, shard 3, part 12 (chunks 28 to 29, 64 models, 233 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c28_g0_ok :
    ∃ ts, checkModelList modelsShard3_c28_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 3 0 (.triStar 5 0 (.triStar 4 0 (.triStar 7 0 (.triStar 7 1 (.triStar 3 1 (.triStar 4 1 (.triStar 6 1 (.failExc10 2 1 6 0x51330b248 (.failContra10 2 2 9 0x185d655140f38d))))))))))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b248))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b248)))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g1_ok :
    ∃ ts, checkModelList modelsShard3_c28_g1 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd207 (.failContra10 2 1 6 0x59538b183)))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247)))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g2_ok :
    ∃ ts, checkModelList modelsShard3_c28_g2 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b247))),
    (.triStar 6 1 (.triStar 9 1 (.failExc10 2 0 8 0x49350f28d2c8 (.failContra10 2 1 6 0x58e247183)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g3_ok :
    ∃ ts, checkModelList modelsShard3_c28_g3 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 4 2 (.triStar 7 0 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59538b243))))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g4_ok :
    ∃ ts, checkModelList modelsShard3_c28_g4 ts = true :=
  ⟨[
    (.triStar 3 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x54e247143)))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g5_ok :
    ∃ ts, checkModelList modelsShard3_c28_g5 ts = true :=
  ⟨[
    (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 3 1 (.triStar 8 0 (.failExc10 2 1 6 0x54e247143 (.failContra10 2 2 7 0x185d644c2c4)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g6_ok :
    ∃ ts, checkModelList modelsShard3_c28_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59538b247)))),
    (.triStar 6 0 (.triStar 5 2 (.failExc10 2 0 6 0x51344e246 (.failContra10 2 1 6 0x59530b203)))),
    (.triStar 4 0 (.triStar 6 2 (.triStar 4 1 (.failExc10 3 0 7 0x154d234b282 (.failContra10 3 1 6 0x59438c207))))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b248)))
  ], by decide +kernel⟩

private theorem certsShard3_c28_g7_ok :
    ∃ ts, checkModelList modelsShard3_c28_g7 ts = true :=
  ⟨[
    (.triStar 7 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b248))),
    (.triStar 3 0 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 7 0x1251328f347 (.failContra10 2 1 6 0x5d638c206))))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c28` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c28_ok :
    ∃ ts, checkModelList modelsShard3_c28 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c28_g0_ok) certsShard3_c28_g1_ok) certsShard3_c28_g2_ok) certsShard3_c28_g3_ok) certsShard3_c28_g4_ok) certsShard3_c28_g5_ok) certsShard3_c28_g6_ok) certsShard3_c28_g7_ok

private theorem certsShard3_c29_g0_ok :
    ∃ ts, checkModelList modelsShard3_c29_g0 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48a185103 (.failContra10 2 1 6 0x51330b207)))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g1_ok :
    ∃ ts, checkModelList modelsShard3_c29_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 4 2 (.triStar 3 1 (.failExc10 2 0 7 0x1251528f348 (.failContra10 2 1 6 0x5d638c1c6))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g2_ok :
    ∃ ts, checkModelList modelsShard3_c29_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59530b1c3))),
    (.triStar 3 2 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g3_ok :
    ∃ ts, checkModelList modelsShard3_c29_g3 ts = true :=
  ⟨[
    (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 1 6 0x59538c1c5)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g4_ok :
    ∃ ts, checkModelList modelsShard3_c29_g4 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 0 (.failExc10 2 1 6 0x59538c1c5 (.failContra10 2 2 6 0x61744b244)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 9 1 (.triStar 3 2 (.failExc10 2 0 6 0x5133cd206 (.failContra10 2 2 6 0x658450103)))),
    (.triStar 3 2 (.triStar 9 1 (.triStar 5 2 (.failExc10 2 0 7 0x12513291386 (.failContra10 2 1 6 0x5d634b248)))))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g5_ok :
    ∃ ts, checkModelList modelsShard3_c29_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d22ca103 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d22ca144 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g6_ok :
    ∃ ts, checkModelList modelsShard3_c29_g6 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 8 0x49350f28d307 (.failContra10 2 1 6 0x5d638b203))))),
    (.triStar 4 1 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6))),
    (.triStar 8 1 (.triStar 4 2 (.failExc10 2 0 8 0x49350f28d307 (.failContra10 2 1 6 0x58e206143)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d22ca143 (.failContra10 2 1 6 0x50c2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c29_g7_ok :
    ∃ ts, checkModelList modelsShard3_c29_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 8 1 (.triStar 3 2 (.failExc10 2 0 8 0x49350f28d307 (.failContra10 2 1 6 0x5d638b206))))),
    (.triStar 5 1 (.triStar 6 1 (.triStar 8 1 (.triStar 7 1 (.triStar 3 0 (.triStar 5 0 (.failExc10 2 0 6 0x51230a103 (.failContra10 2 2 9 0x185d655140e34f)))))))),
    (.triStar 2 2 (.triStar 2 0 (.failExc10 4 0 6 0x61640e247 (.failContra10 4 1 6 0x4d22ca185)))),
    (.triStar 8 1 (.triStar 5 1 (.triStar 7 1 (.triStar 9 1 (.triStar 3 0 (.triStar 4 0 (.failExc10 2 0 6 0x5122ca103 (.failContra10 2 2 9 0x1661754f45034e))))))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c29` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c29_ok :
    ∃ ts, checkModelList modelsShard3_c29 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c29_g0_ok) certsShard3_c29_g1_ok) certsShard3_c29_g2_ok) certsShard3_c29_g3_ok) certsShard3_c29_g4_ok) certsShard3_c29_g5_ok) certsShard3_c29_g6_ok) certsShard3_c29_g7_ok

end ClassicalSchur.TriangleRamseyFour62
