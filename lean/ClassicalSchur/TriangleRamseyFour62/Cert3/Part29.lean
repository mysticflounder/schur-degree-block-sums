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
# Mode-1 refutation certificates, shard 3, part 29 (chunks 62 to 63, 42 models, 149 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c62_g0_ok :
    ∃ ts, checkModelList modelsShard3_c62_g0 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cc2c7 (.failContra10 2 1 6 0x55438d205)))),
    (.triStar 8 1 (.triStar 7 0 (.failExc10 2 0 6 0x5123cc2c7 (.failContra10 2 2 6 0x59544d244)))),
    (.triStar 8 1 (.triStar 3 2 (.failExc10 2 0 6 0x4d244c285 (.failContra10 2 1 6 0x5943cd247)))),
    (.triStar 10 1 (.triStar 3 0 (.triStar 6 2 (.failExc10 2 1 7 0x1349438d308 (.failContra10 2 2 6 0x5d64502c9)))))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g1_ok :
    ∃ ts, checkModelList modelsShard3_c62_g1 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 6 0x5d64502c9))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x5533cd207))),
    (.triStar 10 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 6 0x5d64502c9))),
    (.triStar 10 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 6 0x5d64502c9)))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g2_ok :
    ∃ ts, checkModelList modelsShard3_c62_g2 ts = true :=
  ⟨[
    (.triStar 10 1 (.failExc10 2 0 6 0x51338d2c9 (.failContra10 2 1 6 0x54f287183))),
    (.triStar 8 1 (.triStar 6 2 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x5543ce207)))),
    (.triStar 6 2 (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x5543ce207)))),
    (.triStar 8 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 6 0x5d64502c9)))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g3_ok :
    ∃ ts, checkModelList modelsShard3_c62_g3 ts = true :=
  ⟨[
    (.triStar 6 0 (.triStar 11 2 (.failExc10 2 0 6 0x4d234c247 (.failContra10 2 1 6 0x5543ce283)))),
    (.triStar 10 1 (.failExc10 2 0 6 0x5133ce2c9 (.failContra10 2 1 6 0x54d287183))),
    (.triStar 8 2 (.triStar 3 0 (.triStar 7 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 4 0 (.triStar 3 0 (.triStar 9 1 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 7 0x1655440f38b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g4_ok :
    ∃ ts, checkModelList modelsShard3_c62_g4 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 3 0 (.triStar 4 2 (.failExc10 2 0 6 0x51340e247 (.failContra10 2 1 6 0x5953cd206)))),
    (.triStar 9 1 (.triStar 11 2 (.failExc10 2 0 7 0x1349438d308 (.failContra10 2 1 6 0x58f247183))))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g5_ok :
    ∃ ts, checkModelList modelsShard3_c62_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 9 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1651745038b))))),
    (.triStar 10 0 (.failExc10 3 1 6 0x54f2481c4 (.failContra10 3 2 6 0x5d444e2c5))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d240c287 (.failContra10 2 1 6 0x54f248183)))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g6_ok :
    ∃ ts, checkModelList modelsShard3_c62_g6 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 5 0 (.failExc10 2 1 6 0x54f247183 (.failContra10 2 2 6 0x5d644e2c4))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c62_g7_ok :
    ∃ ts, checkModelList modelsShard3_c62_g7 ts = true :=
  ⟨[
    (.triStar 10 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d240c286 (.failContra10 2 1 6 0x5543cd243)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 3 0 (.failExc10 2 1 6 0x5953ce1c6 (.failContra10 2 2 6 0x5d12c9144))),
    (.triStar 11 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c62` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c62_ok :
    ∃ ts, checkModelList modelsShard3_c62 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c62_g0_ok) certsShard3_c62_g1_ok) certsShard3_c62_g2_ok) certsShard3_c62_g3_ok) certsShard3_c62_g4_ok) certsShard3_c62_g5_ok) certsShard3_c62_g6_ok) certsShard3_c62_g7_ok

private theorem certsShard3_c63_g0_ok :
    ∃ ts, checkModelList modelsShard3_c63_g0 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 5 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x5543ce207)))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x5543ce207)))),
    (.triStar 5 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x5543ce207)))),
    (.triStar 4 0 (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x5543ce207))))
  ], by decide +kernel⟩

private theorem certsShard3_c63_g1_ok :
    ∃ ts, checkModelList modelsShard3_c63_g1 ts = true :=
  ⟨[
    (.triStar 6 1 (.failExc10 2 0 6 0x51338c103 (.failContra10 2 1 6 0x54f207185))),
    (.triStar 2 2 (.failExc10 3 0 6 0x5123cd288 (.failContra10 3 1 6 0x4ce2c91c4))),
    (.triStar 5 0 (.triStar 10 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c)))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c))))
  ], by decide +kernel⟩

private theorem certsShard3_c63_g2_ok :
    ∃ ts, checkModelList modelsShard3_c63_g2 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x144d540f38c)))),
    (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 6 0x48d2ca248 (.failContra10 2 2 7 0x1551340f38c))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c63` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c63_ok :
    ∃ ts, checkModelList modelsShard3_c63 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (certsShard3_c63_g0_ok) certsShard3_c63_g1_ok) certsShard3_c63_g2_ok

end ClassicalSchur.TriangleRamseyFour62
