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
# Mode-1 refutation certificates, shard 3, part 26 (chunks 56 to 57, 64 models, 204 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c56_g0_ok :
    ∃ ts, checkModelList modelsShard3_c56_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 11 2 (.failExc10 2 1 6 0x51338d248 (.failContra10 2 2 6 0x5d544f2ca)))),
    (.triStar 4 0 (.triStar 6 0 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 6 0x5d544f2ca)))),
    (.triStar 11 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247)))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g1_ok :
    ∃ ts, checkModelList modelsShard3_c56_g1 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc287 (.failContra10 2 1 6 0x50d2c8183))),
    (.triStar 11 1 (.triStar 5 0 (.failExc10 4 0 6 0x5d244c242 (.failContra10 4 1 6 0x51338d283))))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g2_ok :
    ∃ ts, checkModelList modelsShard3_c56_g2 ts = true :=
  ⟨[
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g3_ok :
    ∃ ts, checkModelList modelsShard3_c56_g3 ts = true :=
  ⟨[
    (.triStar 8 1 (.triStar 11 1 (.failExc10 2 0 6 0x4d23cc287 (.failContra10 2 2 6 0x5d6450144)))),
    (.triStar 6 0 (.failExc10 2 1 6 0x51338d248 (.failContra10 2 2 6 0x5d544f2ca))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 5 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248)))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g4_ok :
    ∃ ts, checkModelList modelsShard3_c56_g4 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc287 (.failContra10 2 1 6 0x50d2c9183))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247)))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g5_ok :
    ∃ ts, checkModelList modelsShard3_c56_g5 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 7 1 (.failExc10 3 1 6 0x54e288102 (.failContra10 3 2 6 0x5d440f185))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g6_ok :
    ∃ ts, checkModelList modelsShard3_c56_g6 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc286 (.failContra10 2 1 6 0x50d2c91c3))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c56_g7_ok :
    ∃ ts, checkModelList modelsShard3_c56_g7 ts = true :=
  ⟨[
    (.triStar 7 1 (.triStar 3 1 (.triStar 8 0 (.failExc10 2 0 6 0x4d23cc286 (.failContra10 2 2 7 0x1655444e344))))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc286 (.failContra10 2 1 6 0x50d2c91c5))),
    (.triStar 6 0 (.triStar 9 1 (.failExc10 2 0 6 0x4d244c2c6 (.failContra10 2 1 6 0x55438d203))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c56` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c56_ok :
    ∃ ts, checkModelList modelsShard3_c56 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c56_g0_ok) certsShard3_c56_g1_ok) certsShard3_c56_g2_ok) certsShard3_c56_g3_ok) certsShard3_c56_g4_ok) certsShard3_c56_g5_ok) certsShard3_c56_g6_ok) certsShard3_c56_g7_ok

private theorem certsShard3_c57_g0_ok :
    ∃ ts, checkModelList modelsShard3_c57_g0 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 3 0 6 0x5533cd282 (.failContra10 3 1 6 0x50e2c81c4))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc287 (.failContra10 2 1 6 0x54e2c8183)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g1_ok :
    ∃ ts, checkModelList modelsShard3_c57_g1 ts = true :=
  ⟨[
    (.triStar 4 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 4 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g2_ok :
    ∃ ts, checkModelList modelsShard3_c57_g2 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 1 6 0x54e2c7183 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g3_ok :
    ∃ ts, checkModelList modelsShard3_c57_g3 ts = true :=
  ⟨[
    (.triStar 11 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc286 (.failContra10 2 1 6 0x55438d1c3)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc286 (.failContra10 2 1 6 0x50e2c7143)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g4_ok :
    ∃ ts, checkModelList modelsShard3_c57_g4 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 2 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc286 (.failContra10 2 1 6 0x55438d2c5)))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d244c2c6 (.failContra10 2 1 6 0x54d289203))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g5_ok :
    ∃ ts, checkModelList modelsShard3_c57_g5 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 9 1 (.failExc10 2 1 6 0x54d2c8183 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 4 1 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g6_ok :
    ∃ ts, checkModelList modelsShard3_c57_g6 ts = true :=
  ⟨[
    (.triStar 2 2 (.triStar 6 1 (.failExc10 4 0 6 0x5d240c2c7 (.failContra10 4 1 6 0x59544d183)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 9 1 (.failExc10 2 1 6 0x54d2c8185 (.failContra10 2 2 6 0x5d6450103))),
    (.triStar 2 0 (.failExc10 3 0 6 0x54f287142 (.failContra10 3 1 6 0x51238c2c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c57_g7_ok :
    ∃ ts, checkModelList modelsShard3_c57_g7 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x4d23cc285 (.failContra10 2 1 6 0x50e2c8183))),
    (.triStar 9 1 (.triStar 4 0 (.failExc10 2 0 6 0x51338d103 (.failContra10 2 2 6 0x5d544f2ca)))),
    (.triStar 8 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cc285 (.failContra10 2 1 6 0x55438d2c6)))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d244c2c5 (.failContra10 2 1 6 0x50d2891c3)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c57` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c57_ok :
    ∃ ts, checkModelList modelsShard3_c57 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c57_g0_ok) certsShard3_c57_g1_ok) certsShard3_c57_g2_ok) certsShard3_c57_g3_ok) certsShard3_c57_g4_ok) certsShard3_c57_g5_ok) certsShard3_c57_g6_ok) certsShard3_c57_g7_ok

end ClassicalSchur.TriangleRamseyFour62
