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
# Mode-1 refutation certificates, shard 3, part 28 (chunks 60 to 61, 64 models, 205 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c60_g0_ok :
    ∃ ts, checkModelList modelsShard3_c60_g0 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 11 2 (.failExc10 2 0 6 0x4d234c288 (.failContra10 2 1 6 0x5543ce1c6)))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g1_ok :
    ∃ ts, checkModelList modelsShard3_c60_g1 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x48c2ca206 (.failContra10 2 1 6 0x51338d1c3))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48c2ca206 (.failContra10 2 1 6 0x5133ce1c5))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g2_ok :
    ∃ ts, checkModelList modelsShard3_c60_g2 ts = true :=
  ⟨[
    (.triStar 11 0 (.failExc10 2 0 6 0x48c2ca206 (.failContra10 2 1 6 0x5543ce1c5))),
    (.triStar 9 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d244f306 (.failContra10 2 1 6 0x58d289203)))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248)))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g3_ok :
    ∃ ts, checkModelList modelsShard3_c60_g3 ts = true :=
  ⟨[
    (.triStar 7 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 9 1 (.failExc10 2 1 6 0x54f207183 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g4_ok :
    ∃ ts, checkModelList modelsShard3_c60_g4 ts = true :=
  ⟨[
    (.triStar 10 0 (.triStar 10 2 (.failExc10 2 0 6 0x4d238c2c6 (.failContra10 2 1 6 0x5543cd203)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 5 2 (.triStar 10 2 (.failExc10 2 0 6 0x4d238c2c6 (.failContra10 2 1 6 0x5543cd207)))),
    (.triStar 5 2 (.triStar 9 2 (.failExc10 2 0 6 0x51344f206 (.failContra10 2 1 6 0x59538d283))))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g5_ok :
    ∃ ts, checkModelList modelsShard3_c60_g5 ts = true :=
  ⟨[
    (.triStar 3 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 6 0 (.triStar 11 2 (.failExc10 2 0 6 0x4d238c287 (.failContra10 2 1 6 0x5543cd203)))),
    (.triStar 10 0 (.failExc10 2 0 6 0x48c2ca1c5 (.failContra10 2 1 6 0x5133ce203)))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g6_ok :
    ∃ ts, checkModelList modelsShard3_c60_g6 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 0 6 0x51338d103 (.failContra10 2 2 6 0x5d64502ca))),
    (.triStar 4 2 (.failExc10 2 0 6 0x48c2ca1c5 (.failContra10 2 1 6 0x5533cd206))),
    (.triStar 9 1 (.failExc10 2 1 6 0x54d2891c3 (.failContra10 2 2 6 0x5d640e2c6))),
    (.triStar 7 0 (.failExc10 2 1 6 0x51238c248 (.failContra10 2 2 6 0x59540f2ca)))
  ], by decide +kernel⟩

private theorem certsShard3_c60_g7_ok :
    ∃ ts, checkModelList modelsShard3_c60_g7 ts = true :=
  ⟨[
    (.triStar 6 2 (.failExc10 3 0 6 0x5523cc2c2 (.failContra10 3 1 6 0x50e2881c4))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 7 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c60` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c60_ok :
    ∃ ts, checkModelList modelsShard3_c60 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c60_g0_ok) certsShard3_c60_g1_ok) certsShard3_c60_g2_ok) certsShard3_c60_g3_ok) certsShard3_c60_g4_ok) certsShard3_c60_g5_ok) certsShard3_c60_g6_ok) certsShard3_c60_g7_ok

private theorem certsShard3_c61_g0_ok :
    ∃ ts, checkModelList modelsShard3_c61_g0 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 1 6 0x54e288183 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 7 0 (.triStar 8 2 (.failExc10 3 0 6 0x5523cc2c2 (.failContra10 3 1 6 0x51338d284)))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 6 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g1_ok :
    ∃ ts, checkModelList modelsShard3_c61_g1 ts = true :=
  ⟨[
    (.triStar 6 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 6 0 (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc2c8 (.failContra10 2 1 6 0x55438d283)))),
    (.triStar 9 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g2_ok :
    ∃ ts, checkModelList modelsShard3_c61_g2 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 1 6 0x54e287183 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 5 2 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 3 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 6 1 (.failExc10 2 0 6 0x4d23cc2c8 (.failContra10 2 1 6 0x50e287143)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g3_ok :
    ∃ ts, checkModelList modelsShard3_c61_g3 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 7 2 (.triStar 6 1 (.failExc10 2 0 6 0x4d23cc2c8 (.failContra10 2 1 6 0x55438d285)))),
    (.triStar 3 0 (.triStar 7 0 (.failExc10 2 1 6 0x51238c248 (.failContra10 2 2 6 0x59540f2ca)))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g4_ok :
    ∃ ts, checkModelList modelsShard3_c61_g4 ts = true :=
  ⟨[
    (.triStar 9 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 9 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d207))),
    (.triStar 3 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248))),
    (.triStar 7 0 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d248)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g5_ok :
    ∃ ts, checkModelList modelsShard3_c61_g5 ts = true :=
  ⟨[
    (.triStar 10 1 (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 7 0x144d23cd30b (.failContra10 2 2 6 0x5d6450144))))),
    (.triStar 5 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g6_ok :
    ∃ ts, checkModelList modelsShard3_c61_g6 ts = true :=
  ⟨[
    (.triStar 9 1 (.failExc10 2 1 6 0x54d2881c3 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 9 1 (.triStar 5 2 (.failExc10 3 0 6 0x59244c286 (.failContra10 3 1 6 0x55438d242)))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d244c286 (.failContra10 2 2 6 0x5d02c7144)))
  ], by decide +kernel⟩

private theorem certsShard3_c61_g7_ok :
    ∃ ts, checkModelList modelsShard3_c61_g7 ts = true :=
  ⟨[
    (.triStar 8 2 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x51338d247))),
    (.triStar 8 1 (.failExc10 2 0 6 0x5123cc2c7 (.failContra10 2 1 6 0x54e288183))),
    (.triStar 9 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 1 6 0x50e2481c6))),
    (.triStar 4 2 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 1 6 0x50e2481c6)))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c61` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c61_ok :
    ∃ ts, checkModelList modelsShard3_c61 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c61_g0_ok) certsShard3_c61_g1_ok) certsShard3_c61_g2_ok) certsShard3_c61_g3_ok) certsShard3_c61_g4_ok) certsShard3_c61_g5_ok) certsShard3_c61_g6_ok) certsShard3_c61_g7_ok

end ClassicalSchur.TriangleRamseyFour62
