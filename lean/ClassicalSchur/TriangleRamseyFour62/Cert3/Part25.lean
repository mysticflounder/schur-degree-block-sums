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
# Mode-1 refutation certificates, shard 3, part 25 (chunks 54 to 55, 64 models, 234 `HTree` nodes)

Each theorem `certsShard3_cK_ok` checks the models of `modelsShard3_cK` with `checkModelList`.
A `decide +kernel` proof here checks at most 4 models (one chunk, or one group
`modelsShard3_cK_gJ` of a chunk) and at most 200 `HTree` nodes.
The tree of a model with more than 200 nodes is checked in pieces (`ClassicalSchur.TriangleRamseyFour62.Split`):
for piece `p`, `…_Dp` is the domain at its root, `…_Tp` the piece with holes, `…_Hp` the hole list, `…_Gp` the
`decide +kernel` check of the piece by `checkHTreeG`, and `…_okp` the check of the grafted subtree by `checkHTree`.
The imports `Models` and `Split` import only `Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

private theorem certsShard3_c54_g0_ok :
    ∃ ts, checkModelList modelsShard3_c54_g0 ts = true :=
  ⟨[
    (.triStar 7 1 (.failExc10 2 1 6 0x54e207185 (.failContra10 2 2 6 0x5d640f289))),
    (.triStar 4 0 (.failExc10 2 1 6 0x5953ce1c6 (.failContra10 2 2 6 0x617450248))),
    (.triStar 5 0 (.triStar 9 1 (.triStar 3 0 (.triStar 8 1 (.triStar 7 0 (.failExc10 2 1 6 0x48c2ca248 (.failContra10 2 2 9 0x165544d140f38d))))))),
    (.triStar 7 0 (.triStar 9 1 (.triStar 3 0 (.triStar 8 1 (.triStar 5 0 (.failExc10 2 1 6 0x48c2ca248 (.failContra10 2 2 9 0x1359551140f38d)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g1_ok :
    ∃ ts, checkModelList modelsShard3_c54_g1 ts = true :=
  ⟨[
    (.triStar 3 0 (.triStar 8 1 (.triStar 5 0 (.triStar 9 1 (.triStar 10 1 (.triStar 6 0 (.failExc10 2 1 6 0x48c2ca248 (.failContra10 2 2 9 0x144d655140e34f)))))))),
    (.triStar 7 1 (.triStar 11 1 (.triStar 3 0 (.triStar 4 0 (.triStar 5 0 (.triStar 9 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 9 0x164d551140f34e)))))))),
    (.triStar 9 1 (.triStar 3 0 (.triStar 5 0 (.triStar 8 1 (.triStar 7 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 9 0x155944d140f38d))))))),
    (.triStar 9 1 (.triStar 3 0 (.triStar 4 0 (.triStar 7 1 (.triStar 8 1 (.failExc10 2 0 6 0x48c185103 (.failContra10 2 2 9 0x145954d140f38d)))))))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g2_ok :
    ∃ ts, checkModelList modelsShard3_c54_g2 ts = true :=
  ⟨[
    (.triStar 4 2 (.failExc10 2 0 6 0x5133cd247 (.failContra10 2 1 6 0x54e288183))),
    (.triStar 5 0 (.triStar 9 2 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 7 0x1551640f38b)))),
    (.triStar 6 0 (.triStar 5 0 (.triStar 9 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1655440f38b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g3_ok :
    ∃ ts, checkModelList modelsShard3_c54_g3 ts = true :=
  ⟨[
    (.triStar 5 0 (.triStar 9 2 (.triStar 9 1 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1655440f38b))))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g4_ok :
    ∃ ts, checkModelList modelsShard3_c54_g4 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc2c7 (.failContra10 2 1 6 0x50e288183))),
    (.triStar 8 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1551640f38b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g5_ok :
    ∃ ts, checkModelList modelsShard3_c54_g5 ts = true :=
  ⟨[
    (.triStar 3 1 (.triStar 7 0 (.triStar 5 0 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 4 0 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 7 0x1655440f38b))))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g6_ok :
    ∃ ts, checkModelList modelsShard3_c54_g6 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 3 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc2c7 (.failContra10 2 1 6 0x55438d206))))
  ], by decide +kernel⟩

private theorem certsShard3_c54_g7_ok :
    ∃ ts, checkModelList modelsShard3_c54_g7 ts = true :=
  ⟨[
    (.triStar 10 2 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c248 (.failContra10 2 2 7 0x1551640f38b))))),
    (.triStar 3 0 (.triStar 5 0 (.triStar 3 1 (.failExc10 2 1 6 0x4d234c289 (.failContra10 2 2 7 0x1551640f38b))))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c54` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c54_ok :
    ∃ ts, checkModelList modelsShard3_c54 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c54_g0_ok) certsShard3_c54_g1_ok) certsShard3_c54_g2_ok) certsShard3_c54_g3_ok) certsShard3_c54_g4_ok) certsShard3_c54_g5_ok) certsShard3_c54_g6_ok) certsShard3_c54_g7_ok

private theorem certsShard3_c55_g0_ok :
    ∃ ts, checkModelList modelsShard3_c55_g0 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc2c7 (.failContra10 2 1 6 0x54e248183)))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g1_ok :
    ∃ ts, checkModelList modelsShard3_c55_g1 ts = true :=
  ⟨[
    (.triStar 9 2 (.triStar 3 1 (.triStar 5 0 (.failExc10 2 1 6 0x4d234c288 (.failContra10 2 2 7 0x1655440f38b))))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g2_ok :
    ∃ ts, checkModelList modelsShard3_c55_g2 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.triStar 8 1 (.triStar 9 2 (.failExc10 2 0 6 0x4d23cc2c7 (.failContra10 2 1 6 0x55438d183)))),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g3_ok :
    ∃ ts, checkModelList modelsShard3_c55_g3 ts = true :=
  ⟨[
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207)),
    (.failExc10 2 0 6 0x48c185103 (.failContra10 2 1 6 0x4cd289207))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g4_ok :
    ∃ ts, checkModelList modelsShard3_c55_g4 ts = true :=
  ⟨[
    (.triStar 10 1 (.failExc10 2 1 6 0x54e247183 (.failContra10 2 2 6 0x5d6450144))),
    (.triStar 4 2 (.triStar 8 1 (.triStar 5 0 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 5 1 (.triStar 5 0 (.triStar 8 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 2 7 0x1755444f38b))))),
    (.triStar 10 1 (.triStar 8 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 2 7 0x1655440f38b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g5_ok :
    ∃ ts, checkModelList modelsShard3_c55_g5 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 10 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1655445038b))))),
    (.triStar 8 1 (.triStar 11 0 (.failExc10 2 0 6 0x4d23cc2c6 (.failContra10 2 1 6 0x55438d243)))),
    (.triStar 8 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1655440f38b)))),
    (.triStar 5 1 (.triStar 4 0 (.triStar 10 1 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 2 7 0x1655445038b)))))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g6_ok :
    ∃ ts, checkModelList modelsShard3_c55_g6 ts = true :=
  ⟨[
    (.triStar 8 1 (.failExc10 2 0 6 0x4d23cc2c6 (.failContra10 2 1 6 0x50e247143))),
    (.triStar 5 2 (.triStar 8 1 (.triStar 4 0 (.failExc10 2 0 6 0x4d234c103 (.failContra10 2 2 7 0x1755444f38b))))),
    (.triStar 7 1 (.triStar 6 0 (.triStar 10 1 (.failExc10 2 0 6 0x4d234c144 (.failContra10 2 2 7 0x1651545038b))))),
    (.triStar 7 1 (.failExc10 2 0 6 0x4d23cc2c6 (.failContra10 2 1 6 0x50e247143)))
  ], by decide +kernel⟩

private theorem certsShard3_c55_g7_ok :
    ∃ ts, checkModelList modelsShard3_c55_g7 ts = true :=
  ⟨[
    (.triStar 4 2 (.triStar 8 1 (.triStar 3 0 (.failExc10 2 0 6 0x4d234c143 (.failContra10 2 2 7 0x1655440f38b))))),
    (.triStar 8 1 (.triStar 5 2 (.failExc10 2 0 6 0x4d23cc2c6 (.failContra10 2 1 6 0x55438d247)))),
    (.triStar 5 2 (.failExc10 2 0 6 0x51344e246 (.failContra10 2 1 6 0x54d2ca203))),
    (.triStar 5 0 (.triStar 6 0 (.failExc10 2 1 6 0x51238c248 (.failContra10 2 2 6 0x5d544f2ca))))
  ], by decide +kernel⟩

/-- Every model of `modelsShard3_c55` is refuted: some list of trees is accepted by
`checkModelList`. -/
theorem certsShard3_c55_ok :
    ∃ ts, checkModelList modelsShard3_c55 ts = true :=
  checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (checkModelList_exists_append (certsShard3_c55_g0_ok) certsShard3_c55_g1_ok) certsShard3_c55_g2_ok) certsShard3_c55_g3_ok) certsShard3_c55_g4_ok) certsShard3_c55_g5_ok) certsShard3_c55_g6_ok) certsShard3_c55_g7_ok

end ClassicalSchur.TriangleRamseyFour62
