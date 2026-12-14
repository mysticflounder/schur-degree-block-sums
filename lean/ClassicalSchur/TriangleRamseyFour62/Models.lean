/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.TriangleRamseyFour62.Checker

@[expose] public section

/-!
# The Mode-1 models of `R_4(3) ≤ 62`: shards, chunks and groups

The research generator `emit_fkr62.cpp` produced the data in this module. It lists the
`4148` canonical Mode-1 models (`ModelSpec`) of the proof of `R_4(3) ≤ 62` as six shards
`modelsShardN`, each the concatenation of chunks `modelsShardN_cK`; a chunk of more than `4`
models is the concatenation of groups `modelsShardN_cK_gJ` of at most `4` models.
`enumMode1Models_eq_shards` in `ClassicalSchur.TriangleRamseyFour62.OrbitTables` proves that the
list `enumMode1Models` computed in Lean is the concatenation of the shards, so these lists are
checked, not trusted. Each chunk is refuted by the theorem `certsShardN_cK_ok` of a module
`CertN/PartJ.lean`, with one `decide +kernel` theorem per group. This module imports only
`ClassicalSchur.TriangleRamseyFour62.Checker`, which imports only core Lean.
-/

namespace ClassicalSchur.TriangleRamseyFour62

/-- Group `0` of `modelsShard0_c0`: entries `0` to `3` of `enumMode1Models` (`4` models). -/
def modelsShard0_c0_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 2, 3], [0, 1, 2, 3]⟩,
  ⟨4, 0, 0, [0, 1, 2, 3], [0, 1, 5, 4]⟩,
  ⟨4, 0, 0, [0, 1, 2, 3], [0, 3, 2, 1]⟩,
  ⟨4, 0, 0, [0, 1, 2, 3], [0, 3, 4, 5]⟩
]

/-- Group `1` of `modelsShard0_c0`: entries `4` to `7` of `enumMode1Models` (`4` models). -/
def modelsShard0_c0_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 2, 3], [0, 4, 3, 2]⟩,
  ⟨4, 0, 0, [0, 1, 2, 4], [0, 1, 2, 4]⟩,
  ⟨4, 0, 0, [0, 1, 2, 4], [0, 1, 5, 3]⟩,
  ⟨4, 0, 0, [0, 1, 2, 4], [0, 3, 2, 5]⟩
]

/-- Group `2` of `modelsShard0_c0`: entries `8` to `9` of `enumMode1Models` (`2` models). -/
def modelsShard0_c0_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 2, 4], [0, 3, 4, 1]⟩,
  ⟨4, 0, 0, [0, 1, 2, 4], [0, 4, 3, 1]⟩
]

/-- Chunk `0` of `modelsShard0`: entries `0` to `9` of `enumMode1Models` (`10` models), in the `3` groups `modelsShard0_c0_g0 ++ … ++ modelsShard0_c0_g2`.
The theorem `certsShard0_c0_ok` in `Cert0/Part0.lean` checks it with `checkModelList`. -/
def modelsShard0_c0 : List ModelSpec :=
  modelsShard0_c0_g0 ++ modelsShard0_c0_g1 ++ modelsShard0_c0_g2

/-- Group `0` of `modelsShard0_c1`: entries `10` to `13` of `enumMode1Models` (`4` models). -/
def modelsShard0_c1_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 4], [0, 1, 3, 4]⟩,
  ⟨4, 0, 0, [0, 1, 3, 4], [0, 1, 4, 3]⟩,
  ⟨4, 0, 0, [0, 1, 3, 4], [0, 3, 1, 5]⟩,
  ⟨4, 0, 0, [0, 1, 3, 4], [0, 3, 5, 1]⟩
]

/-- Group `1` of `modelsShard0_c1`: entries `14` to `17` of `enumMode1Models` (`4` models). -/
def modelsShard0_c1_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 4], [0, 4, 1, 2]⟩,
  ⟨4, 0, 0, [0, 2, 3, 4], [0, 1, 2, 3]⟩,
  ⟨4, 0, 0, [0, 2, 3, 4], [0, 1, 5, 4]⟩,
  ⟨4, 0, 0, [0, 2, 3, 4], [0, 3, 2, 1]⟩
]

/-- Group `2` of `modelsShard0_c1`: entries `18` to `19` of `enumMode1Models` (`2` models). -/
def modelsShard0_c1_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 3, 4], [0, 3, 4, 5]⟩,
  ⟨4, 0, 0, [0, 2, 3, 4], [0, 4, 3, 2]⟩
]

/-- Chunk `1` of `modelsShard0`: entries `10` to `19` of `enumMode1Models` (`10` models), in the `3` groups `modelsShard0_c1_g0 ++ … ++ modelsShard0_c1_g2`.
The theorem `certsShard0_c1_ok` in `Cert0/Part0.lean` checks it with `checkModelList`. -/
def modelsShard0_c1 : List ModelSpec :=
  modelsShard0_c1_g0 ++ modelsShard0_c1_g1 ++ modelsShard0_c1_g2

/-- Group `0` of `modelsShard0_c2`: entries `20` to `23` of `enumMode1Models` (`4` models). -/
def modelsShard0_c2_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 3, 4], [0, 6, 11, 13]⟩,
  ⟨4, 0, 0, [1, 2, 3, 4], [0, 7, 13, 11]⟩,
  ⟨4, 0, 0, [1, 2, 3, 4], [0, 7, 13, 15]⟩,
  ⟨4, 0, 0, [1, 2, 3, 4], [0, 7, 14, 11]⟩
]

/-- Group `1` of `modelsShard0_c2`: entries `24` to `26` of `enumMode1Models` (`3` models). -/
def modelsShard0_c2_g1 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 3, 4], [0, 8, 12, 14]⟩,
  ⟨4, 0, 0, [1, 2, 3, 4], [0, 8, 13, 11]⟩,
  ⟨4, 0, 0, [0, 1, 3, 5], [0, 1, 3, 5]⟩
]

/-- Chunk `2` of `modelsShard0`: entries `20` to `26` of `enumMode1Models` (`7` models), in the `2` groups `modelsShard0_c2_g0 ++ … ++ modelsShard0_c2_g1`.
The theorem `certsShard0_c2_ok` in `Cert0/Part0.lean` checks it with `checkModelList`. -/
def modelsShard0_c2 : List ModelSpec :=
  modelsShard0_c2_g0 ++ modelsShard0_c2_g1

/-- Group `0` of `modelsShard0_c3`: entries `27` to `30` of `enumMode1Models` (`4` models). -/
def modelsShard0_c3_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 5], [0, 1, 4, 2]⟩,
  ⟨4, 0, 0, [0, 1, 3, 5], [0, 3, 1, 4]⟩,
  ⟨4, 0, 0, [0, 1, 3, 5], [0, 3, 5, 2]⟩,
  ⟨4, 0, 0, [0, 1, 3, 5], [0, 4, 1, 3]⟩
]

/-- Group `1` of `modelsShard0_c3`: entries `31` to `34` of `enumMode1Models` (`4` models). -/
def modelsShard0_c3_g1 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 3, 5], [0, 6, 11, 8]⟩,
  ⟨4, 0, 0, [1, 2, 3, 5], [0, 7, 13, 10]⟩,
  ⟨4, 0, 0, [1, 2, 3, 5], [0, 7, 14, 9]⟩,
  ⟨4, 0, 0, [1, 2, 3, 5], [0, 8, 12, 10]⟩
]

/-- Group `2` of `modelsShard0_c3`: entries `35` to `36` of `enumMode1Models` (`2` models). -/
def modelsShard0_c3_g2 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 3, 5], [0, 8, 13, 6]⟩,
  ⟨4, 0, 0, [1, 2, 3, 5], [0, 8, 13, 10]⟩
]

/-- Chunk `3` of `modelsShard0`: entries `27` to `36` of `enumMode1Models` (`10` models), in the `3` groups `modelsShard0_c3_g0 ++ … ++ modelsShard0_c3_g2`.
The theorem `certsShard0_c3_ok` in `Cert0/Part0.lean` checks it with `checkModelList`. -/
def modelsShard0_c3 : List ModelSpec :=
  modelsShard0_c3_g0 ++ modelsShard0_c3_g1 ++ modelsShard0_c3_g2

/-- Group `0` of `modelsShard0_c4`: entries `37` to `40` of `enumMode1Models` (`4` models). -/
def modelsShard0_c4_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 4, 5], [0, 1, 2, 3]⟩,
  ⟨4, 0, 0, [0, 3, 4, 5], [0, 1, 5, 4]⟩,
  ⟨4, 0, 0, [0, 3, 4, 5], [0, 3, 2, 1]⟩,
  ⟨4, 0, 0, [0, 3, 4, 5], [0, 3, 4, 5]⟩
]

/-- Group `1` of `modelsShard0_c4`: entries `41` to `44` of `enumMode1Models` (`4` models). -/
def modelsShard0_c4_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 4, 5], [0, 4, 3, 2]⟩,
  ⟨4, 0, 0, [1, 3, 4, 5], [0, 11, 13, 7]⟩,
  ⟨4, 0, 0, [1, 3, 4, 5], [0, 11, 13, 8]⟩,
  ⟨4, 0, 0, [1, 3, 4, 5], [0, 11, 14, 7]⟩
]

/-- Group `2` of `modelsShard0_c4`: entries `45` to `46` of `enumMode1Models` (`2` models). -/
def modelsShard0_c4_g2 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 4, 5], [0, 13, 11, 6]⟩,
  ⟨4, 0, 0, [1, 3, 4, 5], [0, 13, 15, 10]⟩
]

/-- Chunk `4` of `modelsShard0`: entries `37` to `46` of `enumMode1Models` (`10` models), in the `3` groups `modelsShard0_c4_g0 ++ … ++ modelsShard0_c4_g2`.
The theorem `certsShard0_c4_ok` in `Cert0/Part0.lean` checks it with `checkModelList`. -/
def modelsShard0_c4 : List ModelSpec :=
  modelsShard0_c4_g0 ++ modelsShard0_c4_g1 ++ modelsShard0_c4_g2

/-- Group `0` of `modelsShard0_c5`: entries `47` to `50` of `enumMode1Models` (`4` models). -/
def modelsShard0_c5_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 4, 5], [0, 14, 11, 9]⟩,
  ⟨4, 0, 0, [0, 1, 2, 6], [0, 1, 2, 6]⟩,
  ⟨4, 0, 0, [0, 1, 2, 6], [0, 3, 4, 10]⟩,
  ⟨4, 0, 0, [0, 1, 2, 6], [0, 4, 3, 10]⟩
]

/-- Group `1` of `modelsShard0_c5`: entries `51` to `54` of `enumMode1Models` (`4` models). -/
def modelsShard0_c5_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 6], [0, 1, 3, 6]⟩,
  ⟨4, 0, 0, [0, 1, 3, 6], [0, 1, 4, 8]⟩,
  ⟨4, 0, 0, [0, 1, 3, 6], [0, 3, 5, 10]⟩,
  ⟨4, 0, 0, [0, 1, 3, 6], [0, 4, 1, 7]⟩
]

/-- Group `2` of `modelsShard0_c5`: entries `55` to `58` of `enumMode1Models` (`4` models). -/
def modelsShard0_c5_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 3, 6], [0, 1, 2, 8]⟩,
  ⟨4, 0, 0, [0, 2, 3, 6], [0, 1, 5, 6]⟩,
  ⟨4, 0, 0, [0, 2, 3, 6], [0, 3, 2, 8]⟩,
  ⟨4, 0, 0, [0, 2, 3, 6], [0, 3, 2, 10]⟩
]

/-- Group `3` of `modelsShard0_c5`: entries `59` to `61` of `enumMode1Models` (`3` models). -/
def modelsShard0_c5_g3 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 3, 6], [0, 3, 4, 8]⟩,
  ⟨4, 0, 0, [0, 2, 3, 6], [0, 4, 3, 7]⟩,
  ⟨4, 0, 0, [1, 2, 3, 6], [0, 6, 11, 2]⟩
]

/-- Chunk `5` of `modelsShard0`: entries `47` to `61` of `enumMode1Models` (`15` models), in the `4` groups `modelsShard0_c5_g0 ++ … ++ modelsShard0_c5_g3`.
The theorem `certsShard0_c5_ok` in `Cert0/Part1.lean` checks it with `checkModelList`. -/
def modelsShard0_c5 : List ModelSpec :=
  modelsShard0_c5_g0 ++ modelsShard0_c5_g1 ++ modelsShard0_c5_g2 ++ modelsShard0_c5_g3

/-- Group `0` of `modelsShard0_c6`: entries `62` to `65` of `enumMode1Models` (`4` models). -/
def modelsShard0_c6_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 3, 6], [0, 7, 13, 5]⟩,
  ⟨4, 0, 0, [1, 2, 3, 6], [0, 7, 14, 4]⟩,
  ⟨4, 0, 0, [1, 2, 3, 6], [0, 8, 12, 1]⟩,
  ⟨4, 0, 0, [0, 1, 4, 6], [0, 1, 4, 6]⟩
]

/-- Group `1` of `modelsShard0_c6`: entries `66` to `69` of `enumMode1Models` (`4` models). -/
def modelsShard0_c6_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 4, 6], [0, 3, 1, 10]⟩,
  ⟨4, 0, 0, [0, 1, 4, 6], [0, 3, 5, 8]⟩,
  ⟨4, 0, 0, [0, 1, 4, 6], [0, 4, 1, 10]⟩,
  ⟨4, 0, 0, [1, 2, 4, 6], [0, 6, 13, 2]⟩
]

/-- Group `2` of `modelsShard0_c6`: entries `70` to `73` of `enumMode1Models` (`4` models). -/
def modelsShard0_c6_g2 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 4, 6], [0, 7, 11, 4]⟩,
  ⟨4, 0, 0, [1, 2, 4, 6], [0, 7, 15, 5]⟩,
  ⟨4, 0, 0, [1, 2, 4, 6], [0, 8, 11, 3]⟩,
  ⟨4, 0, 0, [1, 2, 4, 6], [0, 8, 14, 1]⟩
]

/-- Group `3` of `modelsShard0_c6`: entries `74` to `77` of `enumMode1Models` (`4` models). -/
def modelsShard0_c6_g3 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 4, 6], [0, 1, 2, 7]⟩,
  ⟨4, 0, 0, [0, 3, 4, 6], [0, 3, 2, 7]⟩,
  ⟨4, 0, 0, [0, 3, 4, 6], [0, 3, 4, 6]⟩,
  ⟨4, 0, 0, [0, 3, 4, 6], [0, 4, 3, 9]⟩
]

/-- Chunk `6` of `modelsShard0`: entries `62` to `77` of `enumMode1Models` (`16` models), in the `4` groups `modelsShard0_c6_g0 ++ … ++ modelsShard0_c6_g3`.
The theorem `certsShard0_c6_ok` in `Cert0/Part1.lean` checks it with `checkModelList`. -/
def modelsShard0_c6 : List ModelSpec :=
  modelsShard0_c6_g0 ++ modelsShard0_c6_g1 ++ modelsShard0_c6_g2 ++ modelsShard0_c6_g3

/-- Group `0` of `modelsShard0_c7`: entries `78` to `81` of `enumMode1Models` (`4` models). -/
def modelsShard0_c7_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 4, 6], [0, 11, 13, 2]⟩,
  ⟨4, 0, 0, [1, 3, 4, 6], [0, 11, 14, 2]⟩,
  ⟨4, 0, 0, [1, 3, 4, 6], [0, 13, 15, 5]⟩,
  ⟨4, 0, 0, [1, 3, 4, 6], [0, 14, 11, 4]⟩
]

/-- Group `1` of `modelsShard0_c7`: entries `82` to `85` of `enumMode1Models` (`4` models). -/
def modelsShard0_c7_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 4, 6], [0, 6, 11, 3]⟩,
  ⟨4, 0, 0, [2, 3, 4, 6], [0, 7, 13, 3]⟩,
  ⟨4, 0, 0, [2, 3, 4, 6], [0, 7, 14, 1]⟩,
  ⟨4, 0, 0, [2, 3, 4, 6], [0, 8, 12, 4]⟩
]

/-- Group `2` of `modelsShard0_c7`: entries `86` to `89` of `enumMode1Models` (`4` models). -/
def modelsShard0_c7_g2 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 4, 6], [0, 8, 13, 2]⟩,
  ⟨4, 0, 0, [0, 3, 5, 6], [0, 1, 3, 7]⟩,
  ⟨4, 0, 0, [0, 3, 5, 6], [0, 1, 4, 9]⟩,
  ⟨4, 0, 0, [0, 3, 5, 6], [0, 3, 1, 7]⟩
]

/-- Group `3` of `modelsShard0_c7`: entries `90` to `93` of `enumMode1Models` (`4` models). -/
def modelsShard0_c7_g3 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 5, 6], [0, 3, 5, 6]⟩,
  ⟨4, 0, 0, [0, 3, 5, 6], [0, 4, 1, 9]⟩,
  ⟨4, 0, 0, [1, 3, 5, 6], [0, 11, 8, 2]⟩,
  ⟨4, 0, 0, [1, 3, 5, 6], [0, 13, 6, 5]⟩
]

/-- Group `4` of `modelsShard0_c7`: entries `94` to `97` of `enumMode1Models` (`4` models). -/
def modelsShard0_c7_g4 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 5, 6], [0, 13, 10, 5]⟩,
  ⟨4, 0, 0, [1, 3, 5, 6], [0, 14, 8, 4]⟩,
  ⟨4, 0, 0, [3, 4, 5, 6], [0, 6, 11, 9]⟩,
  ⟨4, 0, 0, [3, 4, 5, 6], [0, 7, 14, 10]⟩
]

/-- Group `5` of `modelsShard0_c7`: entry `98` of `enumMode1Models` (`1` model). -/
def modelsShard0_c7_g5 : List ModelSpec := [
  ⟨4, 0, 0, [3, 4, 5, 6], [0, 8, 12, 6]⟩
]

/-- Chunk `7` of `modelsShard0`: entries `78` to `98` of `enumMode1Models` (`21` models), in the `6` groups `modelsShard0_c7_g0 ++ … ++ modelsShard0_c7_g5`.
The theorem `certsShard0_c7_ok` in `Cert0/Part1.lean` checks it with `checkModelList`. -/
def modelsShard0_c7 : List ModelSpec :=
  modelsShard0_c7_g0 ++ modelsShard0_c7_g1 ++ modelsShard0_c7_g2 ++ modelsShard0_c7_g3 ++ modelsShard0_c7_g4 ++ modelsShard0_c7_g5

/-- Group `0` of `modelsShard0_c8`: entries `99` to `102` of `enumMode1Models` (`4` models). -/
def modelsShard0_c8_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 7], [0, 1, 3, 7]⟩,
  ⟨4, 0, 0, [0, 1, 3, 7], [0, 1, 4, 9]⟩,
  ⟨4, 0, 0, [0, 1, 3, 7], [0, 3, 1, 7]⟩,
  ⟨4, 0, 0, [0, 1, 3, 7], [0, 3, 5, 6]⟩
]

/-- Group `1` of `modelsShard0_c8`: entries `103` to `106` of `enumMode1Models` (`4` models). -/
def modelsShard0_c8_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 7], [0, 4, 1, 9]⟩,
  ⟨4, 0, 0, [0, 2, 3, 7], [0, 1, 2, 10]⟩,
  ⟨4, 0, 0, [0, 2, 3, 7], [0, 1, 5, 10]⟩,
  ⟨4, 0, 0, [0, 2, 3, 7], [0, 3, 4, 9]⟩
]

/-- Group `2` of `modelsShard0_c8`: entries `107` to `110` of `enumMode1Models` (`4` models). -/
def modelsShard0_c8_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 3, 7], [0, 4, 3, 6]⟩,
  ⟨4, 0, 0, [1, 2, 3, 7], [0, 6, 11, 9]⟩,
  ⟨4, 0, 0, [1, 2, 3, 7], [0, 7, 14, 10]⟩,
  ⟨4, 0, 0, [1, 2, 3, 7], [0, 8, 12, 6]⟩
]

/-- Group `3` of `modelsShard0_c8`: entries `111` to `114` of `enumMode1Models` (`4` models). -/
def modelsShard0_c8_g3 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 4, 7], [0, 1, 4, 7]⟩,
  ⟨4, 0, 0, [0, 1, 4, 7], [0, 3, 1, 6]⟩,
  ⟨4, 0, 0, [0, 1, 4, 7], [0, 3, 5, 7]⟩,
  ⟨4, 0, 0, [0, 1, 4, 7], [0, 4, 1, 8]⟩
]

/-- Group `4` of `modelsShard0_c8`: entries `115` to `117` of `enumMode1Models` (`3` models). -/
def modelsShard0_c8_g4 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 4, 7], [0, 1, 3, 10]⟩,
  ⟨4, 0, 0, [0, 2, 4, 7], [0, 1, 4, 10]⟩,
  ⟨4, 0, 0, [0, 2, 4, 7], [0, 3, 5, 9]⟩
]

/-- Chunk `8` of `modelsShard0`: entries `99` to `117` of `enumMode1Models` (`19` models), in the `5` groups `modelsShard0_c8_g0 ++ … ++ modelsShard0_c8_g4`.
The theorem `certsShard0_c8_ok` in `Cert0/Part1.lean` checks it with `checkModelList`. -/
def modelsShard0_c8 : List ModelSpec :=
  modelsShard0_c8_g0 ++ modelsShard0_c8_g1 ++ modelsShard0_c8_g2 ++ modelsShard0_c8_g3 ++ modelsShard0_c8_g4

/-- Group `0` of `modelsShard0_c9`: entries `118` to `121` of `enumMode1Models` (`4` models). -/
def modelsShard0_c9_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 4, 7], [0, 4, 1, 6]⟩,
  ⟨4, 0, 0, [1, 2, 4, 7], [0, 6, 13, 9]⟩,
  ⟨4, 0, 0, [1, 2, 4, 7], [0, 7, 11, 10]⟩,
  ⟨4, 0, 0, [1, 2, 4, 7], [0, 8, 11, 10]⟩
]

/-- Group `1` of `modelsShard0_c9`: entries `122` to `123` of `enumMode1Models` (`2` models). -/
def modelsShard0_c9_g1 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 4, 7], [0, 8, 14, 6]⟩,
  ⟨4, 0, 0, [0, 3, 4, 7], [0, 1, 2, 9]⟩
]

/-- Chunk `9` of `modelsShard0`: entries `118` to `123` of `enumMode1Models` (`6` models), in the `2` groups `modelsShard0_c9_g0 ++ … ++ modelsShard0_c9_g1`.
The theorem `certsShard0_c9_ok` in `Cert0/Part2.lean` checks it with `checkModelList`. -/
def modelsShard0_c9 : List ModelSpec :=
  modelsShard0_c9_g0 ++ modelsShard0_c9_g1

/-- Group `0` of `modelsShard0_c10`: entries `124` to `127` of `enumMode1Models` (`4` models). -/
def modelsShard0_c10_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 4, 7], [0, 1, 5, 7]⟩,
  ⟨4, 0, 0, [0, 3, 4, 7], [0, 1, 5, 9]⟩,
  ⟨4, 0, 0, [0, 3, 4, 7], [0, 3, 2, 6]⟩,
  ⟨4, 0, 0, [0, 3, 4, 7], [0, 3, 4, 7]⟩
]

/-- Group `1` of `modelsShard0_c10`: entries `128` to `129` of `enumMode1Models` (`2` models). -/
def modelsShard0_c10_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 4, 7], [0, 4, 3, 8]⟩,
  ⟨4, 0, 0, [1, 3, 4, 7], [0, 11, 13, 9]⟩
]

/-- Chunk `10` of `modelsShard0`: entries `124` to `129` of `enumMode1Models` (`6` models), in the `2` groups `modelsShard0_c10_g0 ++ … ++ modelsShard0_c10_g1`.
The theorem `certsShard0_c10_ok` in `Cert0/Part2.lean` checks it with `checkModelList`. -/
def modelsShard0_c10 : List ModelSpec :=
  modelsShard0_c10_g0 ++ modelsShard0_c10_g1

/-- Group `0` of `modelsShard0_c11`: entries `130` to `133` of `enumMode1Models` (`4` models). -/
def modelsShard0_c11_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 4, 7], [0, 11, 14, 6]⟩,
  ⟨4, 0, 0, [1, 3, 4, 7], [0, 13, 15, 8]⟩,
  ⟨4, 0, 0, [1, 3, 4, 7], [0, 14, 11, 10]⟩,
  ⟨4, 0, 0, [2, 3, 4, 7], [0, 6, 11, 12]⟩
]

/-- Group `1` of `modelsShard0_c11`: entries `134` to `137` of `enumMode1Models` (`4` models). -/
def modelsShard0_c11_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 4, 7], [0, 7, 13, 14]⟩,
  ⟨4, 0, 0, [2, 3, 4, 7], [0, 7, 14, 13]⟩,
  ⟨4, 0, 0, [2, 3, 4, 7], [0, 8, 12, 13]⟩,
  ⟨4, 0, 0, [2, 3, 4, 7], [0, 8, 13, 12]⟩
]

/-- Chunk `11` of `modelsShard0`: entries `130` to `137` of `enumMode1Models` (`8` models), in the `2` groups `modelsShard0_c11_g0 ++ … ++ modelsShard0_c11_g1`.
The theorem `certsShard0_c11_ok` in `Cert0/Part2.lean` checks it with `checkModelList`. -/
def modelsShard0_c11 : List ModelSpec :=
  modelsShard0_c11_g0 ++ modelsShard0_c11_g1

/-- Chunk `12` of `modelsShard0`: entries `138` to `141` of `enumMode1Models` (`4` models).
The theorem `certsShard0_c12_ok` in `Cert0/Part2.lean` checks it with `checkModelList`. -/
def modelsShard0_c12 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 5, 7], [0, 1, 2, 9]⟩,
  ⟨4, 0, 0, [0, 1, 5, 7], [0, 1, 5, 7]⟩,
  ⟨4, 0, 0, [0, 1, 5, 7], [0, 1, 5, 9]⟩,
  ⟨4, 0, 0, [0, 1, 5, 7], [0, 3, 2, 6]⟩
]

/-- Group `0` of `modelsShard0_c13`: entries `142` to `145` of `enumMode1Models` (`4` models). -/
def modelsShard0_c13_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 5, 7], [0, 3, 4, 7]⟩,
  ⟨4, 0, 0, [0, 1, 5, 7], [0, 4, 3, 8]⟩,
  ⟨4, 0, 0, [0, 2, 5, 7], [0, 1, 3, 10]⟩,
  ⟨4, 0, 0, [0, 2, 5, 7], [0, 1, 4, 10]⟩
]

/-- Group `1` of `modelsShard0_c13`: entries `146` to `148` of `enumMode1Models` (`3` models). -/
def modelsShard0_c13_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 5, 7], [0, 3, 5, 9]⟩,
  ⟨4, 0, 0, [0, 2, 5, 7], [0, 4, 1, 6]⟩,
  ⟨4, 0, 0, [1, 2, 5, 7], [0, 6, 8, 9]⟩
]

/-- Chunk `13` of `modelsShard0`: entries `142` to `148` of `enumMode1Models` (`7` models), in the `2` groups `modelsShard0_c13_g0 ++ … ++ modelsShard0_c13_g1`.
The theorem `certsShard0_c13_ok` in `Cert0/Part2.lean` checks it with `checkModelList`. -/
def modelsShard0_c13 : List ModelSpec :=
  modelsShard0_c13_g0 ++ modelsShard0_c13_g1

/-- Group `0` of `modelsShard0_c14`: entries `149` to `152` of `enumMode1Models` (`4` models). -/
def modelsShard0_c14_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 5, 7], [0, 7, 9, 10]⟩,
  ⟨4, 0, 0, [1, 2, 5, 7], [0, 7, 10, 9]⟩,
  ⟨4, 0, 0, [1, 2, 5, 7], [0, 8, 6, 10]⟩,
  ⟨4, 0, 0, [1, 2, 5, 7], [0, 8, 10, 6]⟩
]

/-- Group `1` of `modelsShard0_c14`: entries `153` to `156` of `enumMode1Models` (`4` models). -/
def modelsShard0_c14_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 5, 7], [0, 1, 4, 7]⟩,
  ⟨4, 0, 0, [0, 3, 5, 7], [0, 3, 1, 6]⟩,
  ⟨4, 0, 0, [0, 3, 5, 7], [0, 3, 5, 7]⟩,
  ⟨4, 0, 0, [0, 3, 5, 7], [0, 4, 1, 8]⟩
]

/-- Chunk `14` of `modelsShard0`: entries `149` to `156` of `enumMode1Models` (`8` models), in the `2` groups `modelsShard0_c14_g0 ++ … ++ modelsShard0_c14_g1`.
The theorem `certsShard0_c14_ok` in `Cert0/Part2.lean` checks it with `checkModelList`. -/
def modelsShard0_c14 : List ModelSpec :=
  modelsShard0_c14_g0 ++ modelsShard0_c14_g1

/-- Group `0` of `modelsShard0_c15`: entries `157` to `160` of `enumMode1Models` (`4` models). -/
def modelsShard0_c15_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 5, 7], [0, 11, 7, 6]⟩,
  ⟨4, 0, 0, [1, 3, 5, 7], [0, 11, 8, 9]⟩,
  ⟨4, 0, 0, [1, 3, 5, 7], [0, 13, 6, 7]⟩,
  ⟨4, 0, 0, [1, 3, 5, 7], [0, 14, 8, 7]⟩
]

/-- Group `1` of `modelsShard0_c15`: entries `161` to `164` of `enumMode1Models` (`4` models). -/
def modelsShard0_c15_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 5, 7], [0, 6, 13, 12]⟩,
  ⟨4, 0, 0, [2, 3, 5, 7], [0, 7, 15, 14]⟩,
  ⟨4, 0, 0, [2, 3, 5, 7], [0, 8, 11, 12]⟩,
  ⟨4, 0, 0, [2, 3, 5, 7], [0, 8, 14, 13]⟩
]

/-- Group `2` of `modelsShard0_c15`: entries `165` to `168` of `enumMode1Models` (`4` models). -/
def modelsShard0_c15_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 4, 5, 7], [0, 1, 2, 6]⟩,
  ⟨4, 0, 0, [0, 4, 5, 7], [0, 3, 4, 10]⟩,
  ⟨4, 0, 0, [0, 4, 5, 7], [0, 4, 3, 10]⟩,
  ⟨4, 0, 0, [1, 4, 5, 7], [0, 11, 6, 10]⟩
]

/-- Group `3` of `modelsShard0_c15`: entry `169` of `enumMode1Models` (`1` model). -/
def modelsShard0_c15_g3 : List ModelSpec := [
  ⟨4, 0, 0, [1, 4, 5, 7], [0, 11, 9, 10]⟩
]

/-- Chunk `15` of `modelsShard0`: entries `157` to `169` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard0_c15_g0 ++ … ++ modelsShard0_c15_g3`.
The theorem `certsShard0_c15_ok` in `Cert0/Part3.lean` checks it with `checkModelList`. -/
def modelsShard0_c15 : List ModelSpec :=
  modelsShard0_c15_g0 ++ modelsShard0_c15_g1 ++ modelsShard0_c15_g2 ++ modelsShard0_c15_g3

/-- Group `0` of `modelsShard0_c16`: entries `170` to `173` of `enumMode1Models` (`4` models). -/
def modelsShard0_c16_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 4, 5, 7], [0, 13, 8, 9]⟩,
  ⟨4, 0, 0, [1, 4, 5, 7], [0, 14, 7, 6]⟩,
  ⟨4, 0, 0, [2, 4, 5, 7], [0, 11, 13, 12]⟩,
  ⟨4, 0, 0, [2, 4, 5, 7], [0, 11, 14, 15]⟩
]

/-- Group `1` of `modelsShard0_c16`: entries `174` to `177` of `enumMode1Models` (`4` models). -/
def modelsShard0_c16_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 4, 5, 7], [0, 13, 11, 12]⟩,
  ⟨4, 0, 0, [2, 4, 5, 7], [0, 13, 15, 14]⟩,
  ⟨4, 0, 0, [2, 4, 5, 7], [0, 14, 11, 15]⟩,
  ⟨4, 0, 0, [0, 3, 6, 7], [0, 3, 6, 7]⟩
]

/-- Group `2` of `modelsShard0_c16`: entries `178` to `181` of `enumMode1Models` (`4` models). -/
def modelsShard0_c16_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 3, 6, 7], [0, 3, 7, 6]⟩,
  ⟨4, 0, 0, [0, 3, 6, 7], [0, 4, 8, 9]⟩,
  ⟨4, 0, 0, [1, 4, 6, 7], [0, 11, 3, 10]⟩,
  ⟨4, 0, 0, [1, 4, 6, 7], [0, 11, 4, 10]⟩
]

/-- Group `3` of `modelsShard0_c16`: entries `182` to `185` of `enumMode1Models` (`4` models). -/
def modelsShard0_c16_g3 : List ModelSpec := [
  ⟨4, 0, 0, [1, 4, 6, 7], [0, 13, 2, 9]⟩,
  ⟨4, 0, 0, [1, 4, 6, 7], [0, 14, 1, 6]⟩,
  ⟨4, 0, 0, [2, 4, 6, 7], [0, 11, 3, 12]⟩,
  ⟨4, 0, 0, [2, 4, 6, 7], [0, 11, 4, 15]⟩
]

/-- Chunk `16` of `modelsShard0`: entries `170` to `185` of `enumMode1Models` (`16` models), in the `4` groups `modelsShard0_c16_g0 ++ … ++ modelsShard0_c16_g3`.
The theorem `certsShard0_c16_ok` in `Cert0/Part3.lean` checks it with `checkModelList`. -/
def modelsShard0_c16 : List ModelSpec :=
  modelsShard0_c16_g0 ++ modelsShard0_c16_g1 ++ modelsShard0_c16_g2 ++ modelsShard0_c16_g3

/-- Chunk `17` of `modelsShard0`: entries `186` to `189` of `enumMode1Models` (`4` models).
The theorem `certsShard0_c17_ok` in `Cert0/Part3.lean` checks it with `checkModelList`. -/
def modelsShard0_c17 : List ModelSpec := [
  ⟨4, 0, 0, [2, 4, 6, 7], [0, 13, 2, 12]⟩,
  ⟨4, 0, 0, [2, 4, 6, 7], [0, 13, 3, 12]⟩,
  ⟨4, 0, 0, [2, 4, 6, 7], [0, 13, 3, 14]⟩,
  ⟨4, 0, 0, [2, 4, 6, 7], [0, 14, 1, 13]⟩
]

/-- Chunk `18` of `modelsShard0`: entries `190` to `191` of `enumMode1Models` (`2` models).
The theorem `certsShard0_c18_ok` in `Cert0/Part3.lean` checks it with `checkModelList`. -/
def modelsShard0_c18 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 3, 8], [0, 1, 3, 8]⟩,
  ⟨4, 0, 0, [0, 1, 3, 8], [0, 3, 1, 8]⟩
]

/-- Chunk `19` of `modelsShard0`: entries `192` to `195` of `enumMode1Models` (`4` models).
The theorem `certsShard0_c19_ok` in `Cert0/Part3.lean` checks it with `checkModelList`. -/
def modelsShard0_c19 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 3, 8], [0, 1, 2, 9]⟩,
  ⟨4, 0, 0, [0, 2, 3, 8], [0, 1, 5, 7]⟩,
  ⟨4, 0, 0, [0, 2, 3, 8], [0, 1, 5, 9]⟩,
  ⟨4, 0, 0, [0, 2, 3, 8], [0, 3, 2, 6]⟩
]

/-- Group `0` of `modelsShard0_c20`: entries `196` to `199` of `enumMode1Models` (`4` models). -/
def modelsShard0_c20_g0 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 3, 8], [0, 3, 4, 7]⟩,
  ⟨4, 0, 0, [0, 2, 3, 8], [0, 4, 3, 8]⟩,
  ⟨4, 0, 0, [0, 1, 4, 8], [0, 1, 3, 6]⟩,
  ⟨4, 0, 0, [0, 1, 4, 8], [0, 1, 4, 8]⟩
]

/-- Group `1` of `modelsShard0_c20`: entries `200` to `203` of `enumMode1Models` (`4` models). -/
def modelsShard0_c20_g1 : List ModelSpec := [
  ⟨4, 0, 0, [0, 1, 4, 8], [0, 3, 5, 10]⟩,
  ⟨4, 0, 0, [0, 1, 4, 8], [0, 4, 1, 7]⟩,
  ⟨4, 0, 0, [0, 2, 4, 8], [0, 1, 3, 7]⟩,
  ⟨4, 0, 0, [0, 2, 4, 8], [0, 1, 4, 9]⟩
]

/-- Group `2` of `modelsShard0_c20`: entries `204` to `207` of `enumMode1Models` (`4` models). -/
def modelsShard0_c20_g2 : List ModelSpec := [
  ⟨4, 0, 0, [0, 2, 4, 8], [0, 3, 1, 7]⟩,
  ⟨4, 0, 0, [0, 2, 4, 8], [0, 3, 5, 6]⟩,
  ⟨4, 0, 0, [0, 2, 4, 8], [0, 4, 1, 9]⟩,
  ⟨4, 0, 0, [1, 2, 4, 8], [0, 6, 13, 5]⟩
]

/-- Group `3` of `modelsShard0_c20`: entry `208` of `enumMode1Models` (`1` model). -/
def modelsShard0_c20_g3 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 4, 8], [0, 7, 15, 3]⟩
]

/-- Chunk `20` of `modelsShard0`: entries `196` to `208` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard0_c20_g0 ++ … ++ modelsShard0_c20_g3`.
The theorem `certsShard0_c20_ok` in `Cert0/Part3.lean` checks it with `checkModelList`. -/
def modelsShard0_c20 : List ModelSpec :=
  modelsShard0_c20_g0 ++ modelsShard0_c20_g1 ++ modelsShard0_c20_g2 ++ modelsShard0_c20_g3

/-- Group `0` of `modelsShard0_c21`: entries `209` to `212` of `enumMode1Models` (`4` models). -/
def modelsShard0_c21_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 2, 4, 8], [0, 8, 11, 2]⟩,
  ⟨4, 0, 0, [1, 2, 4, 8], [0, 8, 14, 4]⟩,
  ⟨4, 0, 0, [1, 3, 4, 8], [0, 11, 13, 5]⟩,
  ⟨4, 0, 0, [2, 3, 4, 8], [0, 7, 13, 8]⟩
]

/-- Group `1` of `modelsShard0_c21`: entries `213` to `216` of `enumMode1Models` (`4` models). -/
def modelsShard0_c21_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 4, 8], [0, 8, 13, 7]⟩,
  ⟨4, 0, 0, [0, 1, 5, 8], [0, 1, 5, 8]⟩,
  ⟨4, 0, 0, [1, 3, 5, 8], [0, 11, 8, 5]⟩,
  ⟨4, 0, 0, [1, 3, 5, 8], [0, 13, 6, 4]⟩
]

/-- Group `2` of `modelsShard0_c21`: entries `217` to `218` of `enumMode1Models` (`2` models). -/
def modelsShard0_c21_g2 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 5, 8], [0, 13, 10, 1]⟩,
  ⟨4, 0, 0, [1, 3, 5, 8], [0, 14, 8, 5]⟩
]

/-- Chunk `21` of `modelsShard0`: entries `209` to `218` of `enumMode1Models` (`10` models), in the `3` groups `modelsShard0_c21_g0 ++ … ++ modelsShard0_c21_g2`.
The theorem `certsShard0_c21_ok` in `Cert0/Part4.lean` checks it with `checkModelList`. -/
def modelsShard0_c21 : List ModelSpec :=
  modelsShard0_c21_g0 ++ modelsShard0_c21_g1 ++ modelsShard0_c21_g2

/-- Group `0` of `modelsShard0_c22`: entries `219` to `222` of `enumMode1Models` (`4` models). -/
def modelsShard0_c22_g0 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 5, 8], [0, 6, 13, 10]⟩,
  ⟨4, 0, 0, [2, 3, 5, 8], [0, 7, 11, 8]⟩,
  ⟨4, 0, 0, [2, 3, 5, 8], [0, 7, 15, 6]⟩,
  ⟨4, 0, 0, [2, 3, 5, 8], [0, 8, 11, 7]⟩
]

/-- Group `1` of `modelsShard0_c22`: entries `223` to `226` of `enumMode1Models` (`4` models). -/
def modelsShard0_c22_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 5, 8], [0, 8, 14, 9]⟩,
  ⟨4, 0, 0, [1, 4, 5, 8], [0, 13, 8, 5]⟩,
  ⟨4, 0, 0, [2, 4, 5, 8], [0, 11, 13, 6]⟩,
  ⟨4, 0, 0, [2, 4, 5, 8], [0, 11, 14, 9]⟩
]

/-- Group `2` of `modelsShard0_c22`: entry `227` of `enumMode1Models` (`1` model). -/
def modelsShard0_c22_g2 : List ModelSpec := [
  ⟨4, 0, 0, [2, 4, 5, 8], [0, 13, 11, 7]⟩
]

/-- Chunk `22` of `modelsShard0`: entries `219` to `227` of `enumMode1Models` (`9` models), in the `3` groups `modelsShard0_c22_g0 ++ … ++ modelsShard0_c22_g2`.
The theorem `certsShard0_c22_ok` in `Cert0/Part4.lean` checks it with `checkModelList`. -/
def modelsShard0_c22 : List ModelSpec :=
  modelsShard0_c22_g0 ++ modelsShard0_c22_g1 ++ modelsShard0_c22_g2

/-- Group `0` of `modelsShard0_c23`: entries `228` to `231` of `enumMode1Models` (`4` models). -/
def modelsShard0_c23_g0 : List ModelSpec := [
  ⟨4, 0, 0, [2, 4, 5, 8], [0, 13, 11, 8]⟩,
  ⟨4, 0, 0, [2, 4, 5, 8], [0, 13, 15, 7]⟩,
  ⟨4, 0, 0, [2, 4, 5, 8], [0, 14, 11, 7]⟩,
  ⟨4, 0, 0, [1, 3, 6, 8], [0, 11, 2, 5]⟩
]

/-- Group `1` of `modelsShard0_c23`: entries `232` to `235` of `enumMode1Models` (`4` models). -/
def modelsShard0_c23_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 3, 6, 8], [0, 8, 2, 7]⟩,
  ⟨4, 0, 0, [2, 4, 6, 8], [0, 11, 3, 9]⟩,
  ⟨4, 0, 0, [2, 4, 6, 8], [0, 11, 4, 6]⟩,
  ⟨4, 0, 0, [2, 4, 6, 8], [0, 13, 2, 7]⟩
]

/-- Group `2` of `modelsShard0_c23`: entries `236` to `239` of `enumMode1Models` (`4` models). -/
def modelsShard0_c23_g2 : List ModelSpec := [
  ⟨4, 0, 0, [2, 4, 6, 8], [0, 14, 1, 10]⟩,
  ⟨4, 0, 0, [2, 5, 6, 8], [0, 11, 2, 7]⟩,
  ⟨4, 0, 0, [2, 4, 7, 8], [0, 13, 12, 7]⟩,
  ⟨4, 0, 0, [2, 5, 7, 8], [0, 11, 12, 7]⟩
]

/-- Group `3` of `modelsShard0_c23`: entry `240` of `enumMode1Models` (`1` model). -/
def modelsShard0_c23_g3 : List ModelSpec := [
  ⟨4, 0, 0, [2, 5, 7, 8], [0, 11, 15, 8]⟩
]

/-- Chunk `23` of `modelsShard0`: entries `228` to `240` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard0_c23_g0 ++ … ++ modelsShard0_c23_g3`.
The theorem `certsShard0_c23_ok` in `Cert0/Part4.lean` checks it with `checkModelList`. -/
def modelsShard0_c23 : List ModelSpec :=
  modelsShard0_c23_g0 ++ modelsShard0_c23_g1 ++ modelsShard0_c23_g2 ++ modelsShard0_c23_g3

/-- Group `0` of `modelsShard0_c24`: entries `241` to `244` of `enumMode1Models` (`4` models). -/
def modelsShard0_c24_g0 : List ModelSpec := [
  ⟨4, 0, 0, [2, 5, 7, 8], [0, 13, 14, 6]⟩,
  ⟨4, 0, 0, [2, 5, 7, 8], [0, 14, 13, 9]⟩,
  ⟨4, 0, 0, [2, 4, 7, 9], [0, 13, 12, 5]⟩,
  ⟨4, 0, 0, [2, 5, 7, 9], [0, 11, 12, 5]⟩
]

/-- Group `1` of `modelsShard0_c24`: entries `245` to `246` of `enumMode1Models` (`2` models). -/
def modelsShard0_c24_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 5, 7, 9], [0, 11, 15, 1]⟩,
  ⟨4, 0, 0, [2, 5, 7, 9], [0, 11, 15, 5]⟩
]

/-- Chunk `24` of `modelsShard0`: entries `241` to `246` of `enumMode1Models` (`6` models), in the `2` groups `modelsShard0_c24_g0 ++ … ++ modelsShard0_c24_g1`.
The theorem `certsShard0_c24_ok` in `Cert0/Part4.lean` checks it with `checkModelList`. -/
def modelsShard0_c24 : List ModelSpec :=
  modelsShard0_c24_g0 ++ modelsShard0_c24_g1

/-- Group `0` of `modelsShard0_c25`: entries `247` to `250` of `enumMode1Models` (`4` models). -/
def modelsShard0_c25_g0 : List ModelSpec := [
  ⟨4, 0, 0, [2, 5, 7, 9], [0, 13, 12, 4]⟩,
  ⟨4, 0, 0, [2, 5, 7, 9], [0, 13, 14, 1]⟩,
  ⟨4, 0, 0, [2, 5, 7, 9], [0, 14, 13, 3]⟩,
  ⟨4, 0, 0, [3, 5, 7, 9], [0, 11, 10, 12]⟩
]

/-- Group `1` of `modelsShard0_c25`: entry `251` of `enumMode1Models` (`1` model). -/
def modelsShard0_c25_g1 : List ModelSpec := [
  ⟨4, 0, 0, [3, 5, 7, 9], [0, 13, 9, 12]⟩
]

/-- Chunk `25` of `modelsShard0`: entries `247` to `251` of `enumMode1Models` (`5` models), in the `2` groups `modelsShard0_c25_g0 ++ … ++ modelsShard0_c25_g1`.
The theorem `certsShard0_c25_ok` in `Cert0/Part4.lean` checks it with `checkModelList`. -/
def modelsShard0_c25 : List ModelSpec :=
  modelsShard0_c25_g0 ++ modelsShard0_c25_g1

/-- Group `0` of `modelsShard0_c26`: entries `252` to `255` of `enumMode1Models` (`4` models). -/
def modelsShard0_c26_g0 : List ModelSpec := [
  ⟨4, 0, 0, [3, 5, 7, 9], [0, 13, 9, 14]⟩,
  ⟨4, 0, 0, [3, 5, 7, 9], [0, 14, 6, 13]⟩,
  ⟨4, 0, 0, [2, 6, 7, 9], [0, 1, 11, 3]⟩,
  ⟨4, 0, 0, [2, 6, 7, 9], [0, 1, 11, 4]⟩
]

/-- Group `1` of `modelsShard0_c26`: entries `256` to `259` of `enumMode1Models` (`4` models). -/
def modelsShard0_c26_g1 : List ModelSpec := [
  ⟨4, 0, 0, [2, 6, 7, 9], [0, 1, 13, 3]⟩,
  ⟨4, 0, 0, [2, 6, 7, 9], [0, 3, 12, 5]⟩,
  ⟨4, 0, 0, [2, 6, 7, 9], [0, 3, 14, 1]⟩,
  ⟨4, 0, 0, [2, 6, 7, 9], [0, 4, 13, 2]⟩
]

/-- Chunk `26` of `modelsShard0`: entries `252` to `259` of `enumMode1Models` (`8` models), in the `2` groups `modelsShard0_c26_g0 ++ … ++ modelsShard0_c26_g1`.
The theorem `certsShard0_c26_ok` in `Cert0/Part4.lean` checks it with `checkModelList`. -/
def modelsShard0_c26 : List ModelSpec :=
  modelsShard0_c26_g0 ++ modelsShard0_c26_g1

/-- Group `0` of `modelsShard0_c27`: entries `260` to `263` of `enumMode1Models` (`4` models). -/
def modelsShard0_c27_g0 : List ModelSpec := [
  ⟨4, 0, 0, [3, 6, 7, 9], [0, 6, 7, 15]⟩,
  ⟨4, 0, 0, [3, 6, 7, 9], [0, 7, 6, 15]⟩,
  ⟨4, 0, 0, [3, 6, 7, 9], [0, 7, 8, 11]⟩,
  ⟨4, 0, 0, [3, 6, 7, 9], [0, 8, 7, 11]⟩
]

/-- Group `1` of `modelsShard0_c27`: entries `264` to `267` of `enumMode1Models` (`4` models). -/
def modelsShard0_c27_g1 : List ModelSpec := [
  ⟨4, 0, 0, [3, 6, 7, 9], [0, 8, 9, 14]⟩,
  ⟨4, 0, 0, [4, 6, 7, 9], [0, 11, 5, 8]⟩,
  ⟨4, 0, 0, [4, 6, 7, 9], [0, 13, 1, 10]⟩,
  ⟨4, 0, 0, [4, 6, 7, 9], [0, 13, 4, 6]⟩
]

/-- Group `2` of `modelsShard0_c27`: entries `268` to `271` of `enumMode1Models` (`4` models). -/
def modelsShard0_c27_g2 : List ModelSpec := [
  ⟨4, 0, 0, [4, 6, 7, 9], [0, 14, 3, 9]⟩,
  ⟨4, 0, 0, [0, 4, 8, 9], [0, 3, 6, 7]⟩,
  ⟨4, 0, 0, [0, 4, 8, 9], [0, 3, 7, 6]⟩,
  ⟨4, 0, 0, [0, 4, 8, 9], [0, 4, 8, 9]⟩
]

/-- Group `3` of `modelsShard0_c27`: entries `272` to `274` of `enumMode1Models` (`3` models). -/
def modelsShard0_c27_g3 : List ModelSpec := [
  ⟨4, 0, 0, [3, 5, 8, 9], [0, 11, 3, 12]⟩,
  ⟨4, 0, 0, [3, 5, 8, 9], [0, 11, 4, 15]⟩,
  ⟨4, 0, 0, [3, 5, 8, 9], [0, 13, 2, 12]⟩
]

/-- Chunk `27` of `modelsShard0`: entries `260` to `274` of `enumMode1Models` (`15` models), in the `4` groups `modelsShard0_c27_g0 ++ … ++ modelsShard0_c27_g3`.
The theorem `certsShard0_c27_ok` in `Cert0/Part5.lean` checks it with `checkModelList`. -/
def modelsShard0_c27 : List ModelSpec :=
  modelsShard0_c27_g0 ++ modelsShard0_c27_g1 ++ modelsShard0_c27_g2 ++ modelsShard0_c27_g3

/-- Group `0` of `modelsShard0_c28`: entries `275` to `278` of `enumMode1Models` (`4` models). -/
def modelsShard0_c28_g0 : List ModelSpec := [
  ⟨4, 0, 0, [3, 5, 8, 9], [0, 13, 3, 12]⟩,
  ⟨4, 0, 0, [3, 5, 8, 9], [0, 13, 3, 14]⟩,
  ⟨4, 0, 0, [3, 5, 8, 9], [0, 14, 1, 13]⟩,
  ⟨4, 0, 0, [4, 6, 8, 9], [0, 11, 7, 8]⟩
]

/-- Group `1` of `modelsShard0_c28`: entries `279` to `281` of `enumMode1Models` (`3` models). -/
def modelsShard0_c28_g1 : List ModelSpec := [
  ⟨4, 0, 0, [4, 6, 8, 9], [0, 11, 8, 7]⟩,
  ⟨4, 0, 0, [4, 6, 8, 9], [0, 13, 6, 10]⟩,
  ⟨4, 0, 0, [4, 6, 8, 9], [0, 13, 10, 6]⟩
]

/-- Chunk `28` of `modelsShard0`: entries `275` to `281` of `enumMode1Models` (`7` models), in the `2` groups `modelsShard0_c28_g0 ++ … ++ modelsShard0_c28_g1`.
The theorem `certsShard0_c28_ok` in `Cert0/Part5.lean` checks it with `checkModelList`. -/
def modelsShard0_c28 : List ModelSpec :=
  modelsShard0_c28_g0 ++ modelsShard0_c28_g1

/-- Group `0` of `modelsShard0_c29`: entries `282` to `285` of `enumMode1Models` (`4` models). -/
def modelsShard0_c29_g0 : List ModelSpec := [
  ⟨4, 0, 0, [4, 6, 8, 9], [0, 14, 8, 9]⟩,
  ⟨4, 0, 0, [5, 7, 8, 9], [0, 1, 13, 4]⟩,
  ⟨4, 0, 0, [5, 7, 8, 9], [0, 3, 14, 5]⟩,
  ⟨4, 0, 0, [5, 7, 8, 9], [0, 4, 13, 1]⟩
]

/-- Group `1` of `modelsShard0_c29`: entries `286` to `289` of `enumMode1Models` (`4` models). -/
def modelsShard0_c29_g1 : List ModelSpec := [
  ⟨4, 0, 0, [3, 5, 7, 10], [0, 14, 6, 4]⟩,
  ⟨4, 0, 0, [4, 6, 7, 10], [0, 13, 1, 4]⟩,
  ⟨4, 0, 0, [4, 6, 7, 10], [0, 13, 4, 1]⟩,
  ⟨4, 0, 0, [4, 6, 7, 10], [0, 14, 3, 5]⟩
]

/-- Group `2` of `modelsShard0_c29`: entries `290` to `293` of `enumMode1Models` (`4` models). -/
def modelsShard0_c29_g2 : List ModelSpec := [
  ⟨4, 0, 0, [1, 7, 8, 10], [0, 6, 1, 15]⟩,
  ⟨4, 0, 0, [1, 7, 8, 10], [0, 7, 4, 11]⟩,
  ⟨4, 0, 0, [1, 7, 8, 10], [0, 7, 5, 15]⟩,
  ⟨4, 0, 0, [1, 7, 8, 10], [0, 8, 1, 14]⟩
]

/-- Group `3` of `modelsShard0_c29`: entry `294` of `enumMode1Models` (`1` model). -/
def modelsShard0_c29_g3 : List ModelSpec := [
  ⟨4, 0, 0, [1, 7, 8, 10], [0, 8, 3, 11]⟩
]

/-- Chunk `29` of `modelsShard0`: entries `282` to `294` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard0_c29_g0 ++ … ++ modelsShard0_c29_g3`.
The theorem `certsShard0_c29_ok` in `Cert0/Part5.lean` checks it with `checkModelList`. -/
def modelsShard0_c29 : List ModelSpec :=
  modelsShard0_c29_g0 ++ modelsShard0_c29_g1 ++ modelsShard0_c29_g2 ++ modelsShard0_c29_g3

/-- Chunk `30` of `modelsShard0`: entry `295` of `enumMode1Models` (`1` model).
The theorem `certsShard0_c30_ok` in `Cert0/Part5.lean` checks it with `checkModelList`. -/
def modelsShard0_c30 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 4, 11], [0, 11, 13, 3]⟩
]

/-- Group `0` of `modelsShard0_c31`: entries `296` to `299` of `enumMode1Models` (`4` models). -/
def modelsShard0_c31_g0 : List ModelSpec := [
  ⟨4, 0, 0, [1, 3, 4, 11], [0, 13, 11, 3]⟩,
  ⟨4, 0, 0, [3, 5, 8, 11], [0, 11, 4, 12]⟩,
  ⟨4, 0, 0, [3, 5, 8, 11], [0, 13, 2, 14]⟩,
  ⟨4, 0, 0, [3, 5, 8, 11], [0, 14, 1, 15]⟩
]

/-- Group `1` of `modelsShard0_c31`: entries `300` to `303` of `enumMode1Models` (`4` models). -/
def modelsShard0_c31_g1 : List ModelSpec := [
  ⟨4, 0, 0, [4, 6, 8, 11], [0, 11, 8, 14]⟩,
  ⟨4, 0, 0, [4, 6, 8, 11], [0, 13, 6, 15]⟩,
  ⟨4, 0, 0, [4, 6, 8, 11], [0, 14, 8, 11]⟩,
  ⟨4, 0, 0, [3, 7, 9, 11], [0, 6, 13, 15]⟩
]

/-- Group `2` of `modelsShard0_c31`: entries `304` to `307` of `enumMode1Models` (`4` models). -/
def modelsShard0_c31_g2 : List ModelSpec := [
  ⟨4, 0, 0, [3, 7, 9, 11], [0, 8, 11, 14]⟩,
  ⟨4, 0, 0, [3, 7, 9, 11], [0, 8, 14, 11]⟩,
  ⟨4, 0, 0, [0, 4, 11, 12], [0, 1, 14, 15]⟩,
  ⟨4, 0, 0, [0, 4, 11, 12], [0, 1, 15, 14]⟩
]

/-- Group `3` of `modelsShard0_c31`: entries `308` to `311` of `enumMode1Models` (`4` models). -/
def modelsShard0_c31_g3 : List ModelSpec := [
  ⟨4, 0, 0, [0, 4, 11, 12], [0, 4, 11, 12]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 4], [0, 1, 2, 3, 4]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 4], [0, 1, 5, 4, 3]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 4], [0, 3, 2, 1, 5]⟩
]

/-- Group `4` of `modelsShard0_c31`: entries `312` to `315` of `enumMode1Models` (`4` models). -/
def modelsShard0_c31_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 3, 4], [0, 3, 4, 5, 1]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 4], [0, 4, 3, 2, 1]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 5], [0, 1, 2, 3, 5]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 5], [0, 1, 5, 4, 2]⟩
]

/-- Group `5` of `modelsShard0_c31`: entries `316` to `318` of `enumMode1Models` (`3` models). -/
def modelsShard0_c31_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 3, 5], [0, 3, 2, 1, 4]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 5], [0, 3, 4, 5, 2]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 5], [0, 4, 3, 2, 5]⟩
]

/-- Chunk `31` of `modelsShard0`: entries `296` to `318` of `enumMode1Models` (`23` models), in the `6` groups `modelsShard0_c31_g0 ++ … ++ modelsShard0_c31_g5`.
The theorem `certsShard0_c31_ok` in `Cert0/Part5.lean` checks it with `checkModelList`. -/
def modelsShard0_c31 : List ModelSpec :=
  modelsShard0_c31_g0 ++ modelsShard0_c31_g1 ++ modelsShard0_c31_g2 ++ modelsShard0_c31_g3 ++ modelsShard0_c31_g4 ++ modelsShard0_c31_g5

/-- Group `0` of `modelsShard0_c32`: entries `319` to `322` of `enumMode1Models` (`4` models). -/
def modelsShard0_c32_g0 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 4, 5], [0, 1, 3, 4, 5]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 5], [0, 1, 4, 3, 2]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 5], [0, 3, 1, 5, 4]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 5], [0, 3, 5, 1, 2]⟩
]

/-- Group `1` of `modelsShard0_c32`: entry `323` of `enumMode1Models` (`1` model). -/
def modelsShard0_c32_g1 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 4, 5], [0, 4, 1, 2, 3]⟩
]

/-- Chunk `32` of `modelsShard0`: entries `319` to `323` of `enumMode1Models` (`5` models), in the `2` groups `modelsShard0_c32_g0 ++ … ++ modelsShard0_c32_g1`.
The theorem `certsShard0_c32_ok` in `Cert0/Part5.lean` checks it with `checkModelList`. -/
def modelsShard0_c32 : List ModelSpec :=
  modelsShard0_c32_g0 ++ modelsShard0_c32_g1

/-- Chunk `33` of `modelsShard0`: entry `324` of `enumMode1Models` (`1` model).
The theorem `certsShard0_c33_ok` in `Cert0/Part6.lean` checks it with `checkModelList`. -/
def modelsShard0_c33 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 4, 5], [0, 6, 11, 13, 8]⟩
]

/-- Shard `0` of the model list: entries `0` to `324` of `enumMode1Models` (`325` models),
in the `34` chunks `modelsShard0_c0 ++ … ++ modelsShard0_c33`; `certsShard0_valid` in
`Cert0.lean` proves `∃ ts, checkModelList modelsShard0 ts = true`. -/
def modelsShard0 : List ModelSpec :=
  modelsShard0_c0 ++ modelsShard0_c1 ++ modelsShard0_c2 ++ modelsShard0_c3 ++ modelsShard0_c4 ++ modelsShard0_c5 ++ modelsShard0_c6 ++ modelsShard0_c7 ++ modelsShard0_c8 ++ modelsShard0_c9 ++ modelsShard0_c10 ++ modelsShard0_c11 ++ modelsShard0_c12 ++ modelsShard0_c13 ++ modelsShard0_c14 ++ modelsShard0_c15 ++ modelsShard0_c16 ++ modelsShard0_c17 ++ modelsShard0_c18 ++ modelsShard0_c19 ++ modelsShard0_c20 ++ modelsShard0_c21 ++ modelsShard0_c22 ++ modelsShard0_c23 ++ modelsShard0_c24 ++ modelsShard0_c25 ++ modelsShard0_c26 ++ modelsShard0_c27 ++ modelsShard0_c28 ++ modelsShard0_c29 ++ modelsShard0_c30 ++ modelsShard0_c31 ++ modelsShard0_c32 ++ modelsShard0_c33

/-- Group `0` of `modelsShard1_c0`: entries `325` to `328` of `enumMode1Models` (`4` models). -/
def modelsShard1_c0_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 4, 5], [0, 7, 13, 15, 10]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 5], [0, 7, 14, 11, 9]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 5], [0, 8, 12, 14, 10]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 5], [0, 8, 13, 11, 6]⟩
]

/-- Group `1` of `modelsShard1_c0`: entries `329` to `332` of `enumMode1Models` (`4` models). -/
def modelsShard1_c0_g1 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 3, 6], [0, 1, 2, 3, 6]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 6], [0, 3, 4, 5, 10]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 6], [0, 4, 3, 2, 10]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 6], [0, 1, 2, 4, 6]⟩
]

/-- Group `2` of `modelsShard1_c0`: entries `333` to `336` of `enumMode1Models` (`4` models). -/
def modelsShard1_c0_g2 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 4, 6], [0, 3, 4, 1, 10]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 6], [0, 4, 3, 1, 10]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 6], [0, 1, 3, 4, 6]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 6], [0, 3, 5, 1, 10]⟩
]

/-- Group `3` of `modelsShard1_c0`: entries `337` to `340` of `enumMode1Models` (`4` models). -/
def modelsShard1_c0_g3 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 4, 6], [0, 4, 1, 2, 7]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 6], [0, 1, 5, 4, 6]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 6], [0, 3, 2, 1, 10]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 6], [0, 3, 4, 5, 8]⟩
]

/-- Group `4` of `modelsShard1_c0`: entries `341` to `343` of `enumMode1Models` (`3` models). -/
def modelsShard1_c0_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 3, 4, 6], [0, 4, 3, 2, 7]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 6], [0, 6, 11, 13, 2]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 6], [0, 7, 13, 15, 5]⟩
]

/-- Chunk `0` of `modelsShard1`: entries `325` to `343` of `enumMode1Models` (`19` models), in the `5` groups `modelsShard1_c0_g0 ++ … ++ modelsShard1_c0_g4`.
The theorem `certsShard1_c0_ok` in `Cert1/Part0.lean` checks it with `checkModelList`. -/
def modelsShard1_c0 : List ModelSpec :=
  modelsShard1_c0_g0 ++ modelsShard1_c0_g1 ++ modelsShard1_c0_g2 ++ modelsShard1_c0_g3 ++ modelsShard1_c0_g4

/-- Group `0` of `modelsShard1_c1`: entries `344` to `347` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 4, 6], [0, 7, 14, 11, 4]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 6], [0, 8, 12, 14, 1]⟩,
  ⟨5, 0, 0, [0, 1, 3, 5, 6], [0, 1, 3, 5, 6]⟩,
  ⟨5, 0, 0, [0, 1, 3, 5, 6], [0, 1, 4, 2, 8]⟩
]

/-- Group `1` of `modelsShard1_c1`: entries `348` to `351` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g1 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 5, 6], [0, 3, 5, 2, 10]⟩,
  ⟨5, 0, 0, [0, 1, 3, 5, 6], [0, 4, 1, 3, 7]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 6], [0, 6, 11, 8, 2]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 6], [0, 7, 13, 10, 5]⟩
]

/-- Group `2` of `modelsShard1_c1`: entries `352` to `355` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g2 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 5, 6], [0, 7, 14, 9, 4]⟩,
  ⟨5, 0, 0, [0, 3, 4, 5, 6], [0, 1, 2, 3, 7]⟩,
  ⟨5, 0, 0, [0, 3, 4, 5, 6], [0, 3, 2, 1, 7]⟩,
  ⟨5, 0, 0, [0, 3, 4, 5, 6], [0, 3, 4, 5, 6]⟩
]

/-- Group `3` of `modelsShard1_c1`: entries `356` to `359` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g3 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 4, 5, 6], [0, 11, 13, 8, 2]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 6], [0, 13, 15, 10, 5]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 6], [0, 14, 11, 9, 4]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 7], [0, 1, 2, 3, 7]⟩
]

/-- Group `4` of `modelsShard1_c1`: entries `360` to `363` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 3, 7], [0, 3, 2, 1, 7]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 7], [0, 3, 4, 5, 6]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 7], [0, 1, 2, 4, 7]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 7], [0, 3, 2, 5, 7]⟩
]

/-- Group `5` of `modelsShard1_c1`: entries `364` to `367` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 4, 7], [0, 3, 4, 1, 6]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 7], [0, 1, 3, 4, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 7], [0, 3, 1, 5, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 7], [0, 3, 5, 1, 6]⟩
]

/-- Group `6` of `modelsShard1_c1`: entries `368` to `371` of `enumMode1Models` (`4` models). -/
def modelsShard1_c1_g6 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 4, 7], [0, 4, 1, 2, 9]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 7], [0, 1, 2, 3, 10]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 7], [0, 1, 5, 4, 10]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 7], [0, 3, 4, 5, 9]⟩
]

/-- Group `7` of `modelsShard1_c1`: entries `372` to `373` of `enumMode1Models` (`2` models). -/
def modelsShard1_c1_g7 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 3, 4, 7], [0, 4, 3, 2, 6]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 7], [0, 6, 11, 13, 9]⟩
]

/-- Chunk `1` of `modelsShard1`: entries `344` to `373` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard1_c1_g0 ++ … ++ modelsShard1_c1_g7`.
The theorem `certsShard1_c1_ok` in `Cert1/Part0.lean` checks it with `checkModelList`. -/
def modelsShard1_c1 : List ModelSpec :=
  modelsShard1_c1_g0 ++ modelsShard1_c1_g1 ++ modelsShard1_c1_g2 ++ modelsShard1_c1_g3 ++ modelsShard1_c1_g4 ++ modelsShard1_c1_g5 ++ modelsShard1_c1_g6 ++ modelsShard1_c1_g7

/-- Group `0` of `modelsShard1_c2`: entries `374` to `377` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 4, 7], [0, 7, 14, 11, 10]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 7], [0, 8, 12, 14, 6]⟩,
  ⟨5, 0, 0, [0, 1, 2, 5, 7], [0, 1, 2, 5, 7]⟩,
  ⟨5, 0, 0, [0, 1, 2, 5, 7], [0, 3, 2, 4, 7]⟩
]

/-- Group `1` of `modelsShard1_c2`: entries `378` to `381` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g1 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 5, 7], [0, 3, 4, 2, 6]⟩,
  ⟨5, 0, 0, [0, 1, 2, 5, 7], [0, 4, 3, 5, 9]⟩,
  ⟨5, 0, 0, [0, 1, 3, 5, 7], [0, 1, 3, 5, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 5, 7], [0, 1, 4, 2, 9]⟩
]

/-- Group `2` of `modelsShard1_c2`: entries `382` to `385` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g2 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 5, 7], [0, 3, 1, 4, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 5, 7], [0, 3, 5, 2, 6]⟩,
  ⟨5, 0, 0, [0, 2, 3, 5, 7], [0, 1, 2, 4, 10]⟩,
  ⟨5, 0, 0, [0, 2, 3, 5, 7], [0, 1, 5, 3, 10]⟩
]

/-- Group `3` of `modelsShard1_c2`: entries `386` to `389` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g3 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 3, 5, 7], [0, 4, 3, 1, 6]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 7], [0, 6, 11, 8, 9]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 7], [0, 7, 14, 9, 10]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 7], [0, 8, 12, 10, 6]⟩
]

/-- Group `4` of `modelsShard1_c2`: entries `390` to `393` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 4, 5, 7], [0, 1, 4, 5, 7]⟩,
  ⟨5, 0, 0, [0, 1, 4, 5, 7], [0, 3, 1, 2, 6]⟩,
  ⟨5, 0, 0, [0, 1, 4, 5, 7], [0, 3, 5, 4, 7]⟩,
  ⟨5, 0, 0, [0, 2, 4, 5, 7], [0, 1, 3, 4, 10]⟩
]

/-- Group `5` of `modelsShard1_c2`: entries `394` to `397` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 4, 5, 7], [0, 1, 4, 3, 10]⟩,
  ⟨5, 0, 0, [0, 2, 4, 5, 7], [0, 4, 1, 2, 6]⟩,
  ⟨5, 0, 0, [1, 2, 4, 5, 7], [0, 6, 13, 8, 9]⟩,
  ⟨5, 0, 0, [1, 2, 4, 5, 7], [0, 7, 11, 9, 10]⟩
]

/-- Group `6` of `modelsShard1_c2`: entries `398` to `401` of `enumMode1Models` (`4` models). -/
def modelsShard1_c2_g6 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 4, 5, 7], [0, 8, 11, 6, 10]⟩,
  ⟨5, 0, 0, [1, 2, 4, 5, 7], [0, 8, 14, 10, 6]⟩,
  ⟨5, 0, 0, [0, 3, 4, 5, 7], [0, 1, 5, 4, 7]⟩,
  ⟨5, 0, 0, [0, 3, 4, 5, 7], [0, 3, 2, 1, 6]⟩
]

/-- Chunk `2` of `modelsShard1`: entries `374` to `401` of `enumMode1Models` (`28` models), in the `7` groups `modelsShard1_c2_g0 ++ … ++ modelsShard1_c2_g6`.
The theorem `certsShard1_c2_ok` in `Cert1/Part0.lean` checks it with `checkModelList`. -/
def modelsShard1_c2 : List ModelSpec :=
  modelsShard1_c2_g0 ++ modelsShard1_c2_g1 ++ modelsShard1_c2_g2 ++ modelsShard1_c2_g3 ++ modelsShard1_c2_g4 ++ modelsShard1_c2_g5 ++ modelsShard1_c2_g6

/-- Group `0` of `modelsShard1_c3`: entries `402` to `405` of `enumMode1Models` (`4` models). -/
def modelsShard1_c3_g0 : List ModelSpec := [
  ⟨5, 0, 0, [0, 3, 4, 5, 7], [0, 3, 4, 5, 7]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 7], [0, 11, 13, 8, 9]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 7], [0, 11, 14, 7, 6]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 7], [0, 14, 11, 9, 10]⟩
]

/-- Group `1` of `modelsShard1_c3`: entries `406` to `409` of `enumMode1Models` (`4` models). -/
def modelsShard1_c3_g1 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 4, 5, 7], [0, 6, 11, 13, 12]⟩,
  ⟨5, 0, 0, [2, 3, 4, 5, 7], [0, 7, 13, 15, 14]⟩,
  ⟨5, 0, 0, [2, 3, 4, 5, 7], [0, 8, 12, 14, 13]⟩,
  ⟨5, 0, 0, [2, 3, 4, 5, 7], [0, 8, 13, 11, 12]⟩
]

/-- Group `2` of `modelsShard1_c3`: entries `410` to `413` of `enumMode1Models` (`4` models). -/
def modelsShard1_c3_g2 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 6, 7], [0, 1, 3, 6, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 6, 7], [0, 1, 4, 8, 9]⟩,
  ⟨5, 0, 0, [0, 1, 3, 6, 7], [0, 3, 5, 10, 6]⟩,
  ⟨5, 0, 0, [0, 1, 4, 6, 7], [0, 1, 4, 6, 7]⟩
]

/-- Group `3` of `modelsShard1_c3`: entries `414` to `417` of `enumMode1Models` (`4` models). -/
def modelsShard1_c3_g3 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 4, 6, 7], [0, 3, 1, 10, 6]⟩,
  ⟨5, 0, 0, [0, 1, 4, 6, 7], [0, 3, 5, 8, 7]⟩,
  ⟨5, 0, 0, [0, 2, 4, 6, 7], [0, 1, 4, 6, 10]⟩,
  ⟨5, 0, 0, [0, 2, 4, 6, 7], [0, 3, 5, 8, 9]⟩
]

/-- Group `4` of `modelsShard1_c3`: entries `418` to `421` of `enumMode1Models` (`4` models). -/
def modelsShard1_c3_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 4, 6, 7], [0, 4, 1, 10, 6]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 7], [0, 6, 13, 2, 9]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 7], [0, 7, 11, 4, 10]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 7], [0, 8, 11, 3, 10]⟩
]

/-- Group `5` of `modelsShard1_c3`: entries `422` to `425` of `enumMode1Models` (`4` models). -/
def modelsShard1_c3_g5 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 4, 6, 7], [0, 8, 14, 1, 6]⟩,
  ⟨5, 0, 0, [0, 3, 4, 6, 7], [0, 3, 2, 7, 6]⟩,
  ⟨5, 0, 0, [0, 3, 4, 6, 7], [0, 3, 4, 6, 7]⟩,
  ⟨5, 0, 0, [0, 3, 4, 6, 7], [0, 4, 3, 9, 8]⟩
]

/-- Group `6` of `modelsShard1_c3`: entries `426` to `428` of `enumMode1Models` (`3` models). -/
def modelsShard1_c3_g6 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 4, 6, 7], [0, 11, 13, 2, 9]⟩,
  ⟨5, 0, 0, [1, 3, 4, 6, 7], [0, 11, 14, 2, 6]⟩,
  ⟨5, 0, 0, [1, 3, 4, 6, 7], [0, 14, 11, 4, 10]⟩
]

/-- Chunk `3` of `modelsShard1`: entries `402` to `428` of `enumMode1Models` (`27` models), in the `7` groups `modelsShard1_c3_g0 ++ … ++ modelsShard1_c3_g6`.
The theorem `certsShard1_c3_ok` in `Cert1/Part1.lean` checks it with `checkModelList`. -/
def modelsShard1_c3 : List ModelSpec :=
  modelsShard1_c3_g0 ++ modelsShard1_c3_g1 ++ modelsShard1_c3_g2 ++ modelsShard1_c3_g3 ++ modelsShard1_c3_g4 ++ modelsShard1_c3_g5 ++ modelsShard1_c3_g6

/-- Group `0` of `modelsShard1_c4`: entries `429` to `432` of `enumMode1Models` (`4` models). -/
def modelsShard1_c4_g0 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 4, 6, 7], [0, 6, 11, 3, 12]⟩,
  ⟨5, 0, 0, [2, 3, 4, 6, 7], [0, 7, 13, 3, 14]⟩,
  ⟨5, 0, 0, [2, 3, 4, 6, 7], [0, 7, 14, 1, 13]⟩,
  ⟨5, 0, 0, [2, 3, 4, 6, 7], [0, 8, 12, 4, 13]⟩
]

/-- Group `1` of `modelsShard1_c4`: entries `433` to `434` of `enumMode1Models` (`2` models). -/
def modelsShard1_c4_g1 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 4, 6, 7], [0, 8, 13, 2, 12]⟩,
  ⟨5, 0, 0, [0, 1, 5, 6, 7], [0, 1, 2, 8, 9]⟩
]

/-- Chunk `4` of `modelsShard1`: entries `429` to `434` of `enumMode1Models` (`6` models), in the `2` groups `modelsShard1_c4_g0 ++ … ++ modelsShard1_c4_g1`.
The theorem `certsShard1_c4_ok` in `Cert1/Part1.lean` checks it with `checkModelList`. -/
def modelsShard1_c4 : List ModelSpec :=
  modelsShard1_c4_g0 ++ modelsShard1_c4_g1

/-- Chunk `5` of `modelsShard1`: entry `435` of `enumMode1Models` (`1` model).
The theorem `certsShard1_c5_ok` in `Cert1/Part2.lean` checks it with `checkModelList`. -/
def modelsShard1_c5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 5, 6, 7], [0, 1, 5, 6, 7]⟩
]

/-- Chunk `6` of `modelsShard1`: entries `436` to `438` of `enumMode1Models` (`3` models).
The theorem `certsShard1_c6_ok` in `Cert1/Part3.lean` checks it with `checkModelList`. -/
def modelsShard1_c6 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 5, 6, 7], [0, 3, 2, 10, 6]⟩,
  ⟨5, 0, 0, [0, 1, 5, 6, 7], [0, 3, 4, 8, 7]⟩,
  ⟨5, 0, 0, [0, 1, 5, 6, 7], [0, 4, 3, 7, 8]⟩
]

/-- Shard `1` of the model list: entries `325` to `438` of `enumMode1Models` (`114` models),
in the `7` chunks `modelsShard1_c0 ++ … ++ modelsShard1_c6`; `certsShard1_valid` in
`Cert1.lean` proves `∃ ts, checkModelList modelsShard1 ts = true`. -/
def modelsShard1 : List ModelSpec :=
  modelsShard1_c0 ++ modelsShard1_c1 ++ modelsShard1_c2 ++ modelsShard1_c3 ++ modelsShard1_c4 ++ modelsShard1_c5 ++ modelsShard1_c6

/-- Group `0` of `modelsShard2_c0`: entries `439` to `442` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g0 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 5, 6, 7], [0, 1, 3, 6, 10]⟩,
  ⟨5, 0, 0, [0, 2, 5, 6, 7], [0, 3, 5, 10, 9]⟩,
  ⟨5, 0, 0, [0, 2, 5, 6, 7], [0, 4, 1, 7, 6]⟩,
  ⟨5, 0, 0, [1, 3, 5, 6, 7], [0, 11, 8, 2, 9]⟩
]

/-- Group `1` of `modelsShard2_c0`: entries `443` to `446` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g1 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 5, 6, 7], [0, 13, 6, 5, 7]⟩,
  ⟨5, 0, 0, [1, 3, 5, 6, 7], [0, 14, 8, 4, 7]⟩,
  ⟨5, 0, 0, [2, 3, 5, 6, 7], [0, 7, 15, 3, 14]⟩,
  ⟨5, 0, 0, [2, 3, 5, 6, 7], [0, 8, 11, 2, 12]⟩
]

/-- Group `2` of `modelsShard2_c0`: entries `447` to `450` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g2 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 5, 6, 7], [0, 8, 14, 4, 13]⟩,
  ⟨5, 0, 0, [1, 4, 5, 6, 7], [0, 11, 6, 3, 10]⟩,
  ⟨5, 0, 0, [1, 4, 5, 6, 7], [0, 11, 9, 4, 10]⟩,
  ⟨5, 0, 0, [1, 4, 5, 6, 7], [0, 13, 8, 2, 9]⟩
]

/-- Group `3` of `modelsShard2_c0`: entries `451` to `454` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g3 : List ModelSpec := [
  ⟨5, 0, 0, [1, 4, 5, 6, 7], [0, 14, 7, 1, 6]⟩,
  ⟨5, 0, 0, [2, 4, 5, 6, 7], [0, 11, 14, 4, 15]⟩,
  ⟨5, 0, 0, [2, 4, 5, 6, 7], [0, 13, 11, 2, 12]⟩,
  ⟨5, 0, 0, [2, 4, 5, 6, 7], [0, 13, 15, 3, 14]⟩
]

/-- Group `4` of `modelsShard2_c0`: entries `455` to `458` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g4 : List ModelSpec := [
  ⟨5, 0, 0, [2, 4, 5, 6, 7], [0, 14, 11, 2, 15]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 8], [0, 1, 2, 3, 8]⟩,
  ⟨5, 0, 0, [0, 1, 2, 3, 8], [0, 3, 2, 1, 8]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 8], [0, 1, 2, 4, 8]⟩
]

/-- Group `5` of `modelsShard2_c0`: entries `459` to `462` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 2, 4, 8], [0, 1, 5, 3, 6]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 8], [0, 3, 2, 5, 10]⟩,
  ⟨5, 0, 0, [0, 1, 2, 4, 8], [0, 4, 3, 1, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 8], [0, 1, 3, 4, 8]⟩
]

/-- Group `6` of `modelsShard2_c0`: entries `463` to `466` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g6 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 3, 4, 8], [0, 1, 5, 4, 9]⟩,
  ⟨5, 0, 0, [0, 2, 3, 4, 8], [0, 4, 3, 2, 8]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 8], [0, 6, 11, 13, 5]⟩,
  ⟨5, 0, 0, [0, 1, 2, 5, 8], [0, 1, 2, 5, 8]⟩
]

/-- Group `7` of `modelsShard2_c0`: entries `467` to `470` of `enumMode1Models` (`4` models). -/
def modelsShard2_c0_g7 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 3, 5, 8], [0, 1, 3, 5, 8]⟩,
  ⟨5, 0, 0, [0, 2, 3, 5, 8], [0, 1, 5, 3, 9]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 8], [0, 6, 11, 8, 5]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 8], [0, 7, 13, 10, 1]⟩
]

/-- Chunk `0` of `modelsShard2`: entries `439` to `470` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard2_c0_g0 ++ … ++ modelsShard2_c0_g7`.
The theorem `certsShard2_c0_ok` in `Cert2/Part0.lean` checks it with `checkModelList`. -/
def modelsShard2_c0 : List ModelSpec :=
  modelsShard2_c0_g0 ++ modelsShard2_c0_g1 ++ modelsShard2_c0_g2 ++ modelsShard2_c0_g3 ++ modelsShard2_c0_g4 ++ modelsShard2_c0_g5 ++ modelsShard2_c0_g6 ++ modelsShard2_c0_g7

/-- Group `0` of `modelsShard2_c1`: entries `471` to `474` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 5, 8], [0, 7, 14, 9, 3]⟩,
  ⟨5, 0, 0, [1, 2, 3, 5, 8], [0, 8, 13, 6, 4]⟩,
  ⟨5, 0, 0, [0, 1, 4, 5, 8], [0, 1, 4, 5, 8]⟩,
  ⟨5, 0, 0, [0, 2, 4, 5, 8], [0, 1, 4, 3, 9]⟩
]

/-- Group `1` of `modelsShard2_c1`: entries `475` to `478` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g1 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 4, 5, 8], [0, 6, 13, 8, 5]⟩,
  ⟨5, 0, 0, [1, 2, 4, 5, 8], [0, 7, 15, 9, 3]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 8], [0, 11, 13, 8, 5]⟩,
  ⟨5, 0, 0, [2, 3, 4, 5, 8], [0, 7, 13, 11, 8]⟩
]

/-- Group `2` of `modelsShard2_c1`: entries `479` to `482` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g2 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 4, 5, 8], [0, 8, 13, 11, 7]⟩,
  ⟨5, 0, 0, [0, 1, 3, 6, 8], [0, 1, 3, 6, 8]⟩,
  ⟨5, 0, 0, [0, 2, 3, 6, 8], [0, 1, 5, 6, 9]⟩,
  ⟨5, 0, 0, [0, 2, 3, 6, 8], [0, 3, 2, 8, 6]⟩
]

/-- Group `3` of `modelsShard2_c1`: entries `483` to `486` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g3 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 6, 8], [0, 6, 11, 2, 5]⟩,
  ⟨5, 0, 0, [0, 1, 4, 6, 8], [0, 1, 4, 6, 8]⟩,
  ⟨5, 0, 0, [0, 1, 4, 6, 8], [0, 3, 5, 8, 10]⟩,
  ⟨5, 0, 0, [0, 1, 4, 6, 8], [0, 4, 1, 10, 7]⟩
]

/-- Group `4` of `modelsShard2_c1`: entries `487` to `490` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 4, 6, 8], [0, 1, 4, 6, 9]⟩,
  ⟨5, 0, 0, [0, 2, 4, 6, 8], [0, 3, 1, 10, 7]⟩,
  ⟨5, 0, 0, [0, 2, 4, 6, 8], [0, 3, 5, 8, 6]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 8], [0, 6, 13, 2, 5]⟩
]

/-- Group `5` of `modelsShard2_c1`: entries `491` to `494` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g5 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 4, 6, 8], [0, 7, 15, 5, 3]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 8], [0, 8, 14, 1, 4]⟩,
  ⟨5, 0, 0, [1, 3, 4, 6, 8], [0, 11, 13, 2, 5]⟩,
  ⟨5, 0, 0, [2, 3, 4, 6, 8], [0, 8, 13, 2, 7]⟩
]

/-- Group `6` of `modelsShard2_c1`: entries `495` to `498` of `enumMode1Models` (`4` models). -/
def modelsShard2_c1_g6 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 5, 6, 8], [0, 1, 3, 6, 9]⟩,
  ⟨5, 0, 0, [2, 3, 5, 6, 8], [0, 8, 11, 2, 7]⟩,
  ⟨5, 0, 0, [2, 4, 5, 6, 8], [0, 13, 11, 2, 7]⟩,
  ⟨5, 0, 0, [2, 4, 5, 6, 8], [0, 14, 11, 2, 7]⟩
]

/-- Group `7` of `modelsShard2_c1`: entries `499` to `500` of `enumMode1Models` (`2` models). -/
def modelsShard2_c1_g7 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 4, 7, 8], [0, 1, 4, 7, 8]⟩,
  ⟨5, 0, 0, [0, 1, 4, 7, 8], [0, 4, 1, 8, 7]⟩
]

/-- Chunk `1` of `modelsShard2`: entries `471` to `500` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard2_c1_g0 ++ … ++ modelsShard2_c1_g7`.
The theorem `certsShard2_c1_ok` in `Cert2/Part0.lean` checks it with `checkModelList`. -/
def modelsShard2_c1 : List ModelSpec :=
  modelsShard2_c1_g0 ++ modelsShard2_c1_g1 ++ modelsShard2_c1_g2 ++ modelsShard2_c1_g3 ++ modelsShard2_c1_g4 ++ modelsShard2_c1_g5 ++ modelsShard2_c1_g6 ++ modelsShard2_c1_g7

/-- Group `0` of `modelsShard2_c2`: entries `501` to `504` of `enumMode1Models` (`4` models). -/
def modelsShard2_c2_g0 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 4, 7, 8], [0, 1, 4, 10, 9]⟩,
  ⟨5, 0, 0, [1, 2, 4, 7, 8], [0, 6, 13, 9, 5]⟩,
  ⟨5, 0, 0, [2, 3, 4, 7, 8], [0, 8, 13, 12, 7]⟩,
  ⟨5, 0, 0, [0, 2, 5, 7, 8], [0, 1, 3, 10, 9]⟩
]

/-- Group `1` of `modelsShard2_c2`: entries `505` to `508` of `enumMode1Models` (`4` models). -/
def modelsShard2_c2_g1 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 5, 7, 8], [0, 6, 8, 9, 5]⟩,
  ⟨5, 0, 0, [1, 2, 5, 7, 8], [0, 7, 9, 10, 3]⟩,
  ⟨5, 0, 0, [1, 2, 5, 7, 8], [0, 8, 6, 10, 4]⟩,
  ⟨5, 0, 0, [2, 3, 5, 7, 8], [0, 7, 15, 14, 6]⟩
]

/-- Group `2` of `modelsShard2_c2`: entries `509` to `512` of `enumMode1Models` (`4` models). -/
def modelsShard2_c2_g2 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 5, 7, 8], [0, 8, 11, 12, 7]⟩,
  ⟨5, 0, 0, [2, 3, 5, 7, 8], [0, 8, 14, 13, 9]⟩,
  ⟨5, 0, 0, [2, 4, 5, 7, 8], [0, 13, 11, 12, 7]⟩,
  ⟨5, 0, 0, [2, 4, 6, 7, 8], [0, 13, 2, 12, 7]⟩
]

/-- Group `3` of `modelsShard2_c2`: entries `513` to `516` of `enumMode1Models` (`4` models). -/
def modelsShard2_c2_g3 : List ModelSpec := [
  ⟨5, 0, 0, [2, 5, 6, 7, 8], [0, 11, 2, 12, 7]⟩,
  ⟨5, 0, 0, [0, 1, 4, 7, 9], [0, 1, 4, 7, 9]⟩,
  ⟨5, 0, 0, [0, 2, 4, 7, 9], [0, 1, 4, 10, 8]⟩,
  ⟨5, 0, 0, [1, 2, 4, 7, 9], [0, 6, 13, 9, 7]⟩
]

/-- Group `4` of `modelsShard2_c2`: entries `517` to `520` of `enumMode1Models` (`4` models). -/
def modelsShard2_c2_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 3, 4, 7, 9], [0, 1, 5, 7, 10]⟩,
  ⟨5, 0, 0, [0, 3, 4, 7, 9], [0, 3, 4, 7, 9]⟩,
  ⟨5, 0, 0, [0, 3, 4, 7, 9], [0, 4, 3, 8, 6]⟩,
  ⟨5, 0, 0, [0, 2, 5, 7, 9], [0, 1, 3, 10, 8]⟩
]

/-- Group `5` of `modelsShard2_c2`: entries `521` to `524` of `enumMode1Models` (`4` models). -/
def modelsShard2_c2_g5 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 5, 7, 9], [0, 6, 8, 9, 7]⟩,
  ⟨5, 0, 0, [1, 2, 5, 7, 9], [0, 7, 9, 10, 8]⟩,
  ⟨5, 0, 0, [1, 2, 5, 7, 9], [0, 7, 10, 9, 6]⟩,
  ⟨5, 0, 0, [1, 2, 5, 7, 9], [0, 8, 6, 10, 7]⟩
]

/-- Group `6` of `modelsShard2_c2`: entries `525` to `527` of `enumMode1Models` (`3` models). -/
def modelsShard2_c2_g6 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 5, 7, 9], [0, 8, 10, 6, 9]⟩,
  ⟨5, 0, 0, [0, 3, 5, 7, 9], [0, 1, 4, 7, 10]⟩,
  ⟨5, 0, 0, [0, 3, 5, 7, 9], [0, 3, 5, 7, 9]⟩
]

/-- Chunk `2` of `modelsShard2`: entries `501` to `527` of `enumMode1Models` (`27` models), in the `7` groups `modelsShard2_c2_g0 ++ … ++ modelsShard2_c2_g6`.
The theorem `certsShard2_c2_ok` in `Cert2/Part1.lean` checks it with `checkModelList`. -/
def modelsShard2_c2 : List ModelSpec :=
  modelsShard2_c2_g0 ++ modelsShard2_c2_g1 ++ modelsShard2_c2_g2 ++ modelsShard2_c2_g3 ++ modelsShard2_c2_g4 ++ modelsShard2_c2_g5 ++ modelsShard2_c2_g6

/-- Group `0` of `modelsShard2_c3`: entries `528` to `531` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g0 : List ModelSpec := [
  ⟨5, 0, 0, [0, 3, 5, 7, 9], [0, 4, 1, 8, 6]⟩,
  ⟨5, 0, 0, [1, 3, 5, 7, 9], [0, 11, 7, 6, 8]⟩,
  ⟨5, 0, 0, [1, 3, 5, 7, 9], [0, 11, 8, 9, 7]⟩,
  ⟨5, 0, 0, [1, 3, 5, 7, 9], [0, 13, 6, 7, 10]⟩
]

/-- Group `1` of `modelsShard2_c3`: entries `532` to `535` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g1 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 5, 7, 9], [0, 14, 8, 7, 9]⟩,
  ⟨5, 0, 0, [2, 3, 5, 7, 9], [0, 6, 13, 12, 4]⟩,
  ⟨5, 0, 0, [2, 3, 5, 7, 9], [0, 7, 15, 14, 2]⟩,
  ⟨5, 0, 0, [2, 3, 5, 7, 9], [0, 8, 11, 12, 5]⟩
]

/-- Group `2` of `modelsShard2_c3`: entries `536` to `539` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g2 : List ModelSpec := [
  ⟨5, 0, 0, [2, 4, 5, 7, 9], [0, 13, 11, 12, 5]⟩,
  ⟨5, 0, 0, [3, 4, 5, 7, 9], [0, 6, 11, 10, 12]⟩,
  ⟨5, 0, 0, [3, 4, 5, 7, 9], [0, 7, 14, 6, 13]⟩,
  ⟨5, 0, 0, [3, 4, 5, 7, 9], [0, 8, 13, 9, 12]⟩
]

/-- Group `3` of `modelsShard2_c3`: entries `540` to `543` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g3 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 6, 7, 9], [0, 1, 6, 10, 8]⟩,
  ⟨5, 0, 0, [0, 3, 6, 7, 9], [0, 3, 6, 7, 9]⟩,
  ⟨5, 0, 0, [0, 3, 6, 7, 9], [0, 3, 7, 6, 9]⟩,
  ⟨5, 0, 0, [0, 3, 6, 7, 9], [0, 4, 8, 9, 6]⟩
]

/-- Group `4` of `modelsShard2_c3`: entries `544` to `547` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g4 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 6, 7, 9], [0, 11, 2, 9, 7]⟩,
  ⟨5, 0, 0, [2, 3, 6, 7, 9], [0, 8, 2, 12, 5]⟩,
  ⟨5, 0, 0, [0, 4, 6, 7, 9], [0, 3, 9, 8, 6]⟩,
  ⟨5, 0, 0, [0, 4, 6, 7, 9], [0, 3, 9, 10, 7]⟩
]

/-- Group `5` of `modelsShard2_c3`: entries `548` to `551` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 4, 6, 7, 9], [0, 4, 6, 7, 9]⟩,
  ⟨5, 0, 0, [1, 4, 6, 7, 9], [0, 13, 2, 9, 7]⟩,
  ⟨5, 0, 0, [2, 4, 6, 7, 9], [0, 13, 2, 12, 5]⟩,
  ⟨5, 0, 0, [2, 4, 6, 7, 9], [0, 13, 3, 12, 5]⟩
]

/-- Group `6` of `modelsShard2_c3`: entries `552` to `555` of `enumMode1Models` (`4` models). -/
def modelsShard2_c3_g6 : List ModelSpec := [
  ⟨5, 0, 0, [3, 4, 6, 7, 9], [0, 6, 8, 7, 11]⟩,
  ⟨5, 0, 0, [3, 4, 6, 7, 9], [0, 7, 9, 8, 14]⟩,
  ⟨5, 0, 0, [3, 4, 6, 7, 9], [0, 7, 10, 6, 13]⟩,
  ⟨5, 0, 0, [3, 4, 6, 7, 9], [0, 8, 10, 9, 12]⟩
]

/-- Group `7` of `modelsShard2_c3`: entries `556` to `557` of `enumMode1Models` (`2` models). -/
def modelsShard2_c3_g7 : List ModelSpec := [
  ⟨5, 0, 0, [2, 5, 6, 7, 9], [0, 11, 2, 12, 5]⟩,
  ⟨5, 0, 0, [2, 5, 6, 7, 9], [0, 11, 2, 15, 5]⟩
]

/-- Chunk `3` of `modelsShard2`: entries `528` to `557` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard2_c3_g0 ++ … ++ modelsShard2_c3_g7`.
The theorem `certsShard2_c3_ok` in `Cert2/Part1.lean` checks it with `checkModelList`. -/
def modelsShard2_c3 : List ModelSpec :=
  modelsShard2_c3_g0 ++ modelsShard2_c3_g1 ++ modelsShard2_c3_g2 ++ modelsShard2_c3_g3 ++ modelsShard2_c3_g4 ++ modelsShard2_c3_g5 ++ modelsShard2_c3_g6 ++ modelsShard2_c3_g7

/-- Group `0` of `modelsShard2_c4`: entries `558` to `561` of `enumMode1Models` (`4` models). -/
def modelsShard2_c4_g0 : List ModelSpec := [
  ⟨5, 0, 0, [3, 5, 6, 7, 9], [0, 11, 9, 10, 12]⟩,
  ⟨5, 0, 0, [3, 5, 6, 7, 9], [0, 13, 8, 9, 14]⟩,
  ⟨5, 0, 0, [3, 5, 6, 7, 9], [0, 14, 7, 6, 15]⟩,
  ⟨5, 0, 0, [4, 5, 6, 7, 9], [0, 7, 13, 4, 6]⟩
]

/-- Group `1` of `modelsShard2_c4`: entries `562` to `565` of `enumMode1Models` (`4` models). -/
def modelsShard2_c4_g1 : List ModelSpec := [
  ⟨5, 0, 0, [4, 5, 6, 7, 9], [0, 7, 14, 5, 8]⟩,
  ⟨5, 0, 0, [4, 5, 6, 7, 9], [0, 8, 12, 3, 9]⟩,
  ⟨5, 0, 0, [0, 1, 4, 8, 9], [0, 1, 3, 6, 7]⟩,
  ⟨5, 0, 0, [0, 1, 4, 8, 9], [0, 1, 4, 8, 9]⟩
]

/-- Group `2` of `modelsShard2_c4`: entries `566` to `569` of `enumMode1Models` (`4` models). -/
def modelsShard2_c4_g2 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 4, 8, 9], [0, 3, 5, 10, 6]⟩,
  ⟨5, 0, 0, [0, 3, 5, 8, 9], [0, 1, 4, 6, 10]⟩,
  ⟨5, 0, 0, [0, 3, 5, 8, 9], [0, 3, 5, 8, 9]⟩,
  ⟨5, 0, 0, [0, 3, 5, 8, 9], [0, 4, 1, 10, 6]⟩
]

/-- Group `3` of `modelsShard2_c4`: entries `570` to `573` of `enumMode1Models` (`4` models). -/
def modelsShard2_c4_g3 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 5, 8, 9], [0, 11, 8, 5, 7]⟩,
  ⟨5, 0, 0, [1, 3, 5, 8, 9], [0, 13, 6, 4, 10]⟩,
  ⟨5, 0, 0, [1, 3, 5, 8, 9], [0, 13, 10, 1, 6]⟩,
  ⟨5, 0, 0, [1, 3, 5, 8, 9], [0, 14, 8, 5, 9]⟩
]

/-- Group `4` of `modelsShard2_c4`: entries `574` to `577` of `enumMode1Models` (`4` models). -/
def modelsShard2_c4_g4 : List ModelSpec := [
  ⟨5, 0, 0, [3, 4, 5, 8, 9], [0, 6, 11, 3, 12]⟩,
  ⟨5, 0, 0, [3, 4, 5, 8, 9], [0, 7, 13, 3, 14]⟩,
  ⟨5, 0, 0, [3, 4, 5, 8, 9], [0, 7, 14, 1, 13]⟩,
  ⟨5, 0, 0, [3, 4, 5, 8, 9], [0, 8, 12, 4, 13]⟩
]

/-- Group `5` of `modelsShard2_c4`: entries `578` to `581` of `enumMode1Models` (`4` models). -/
def modelsShard2_c4_g5 : List ModelSpec := [
  ⟨5, 0, 0, [3, 4, 5, 8, 9], [0, 8, 13, 2, 12]⟩,
  ⟨5, 0, 0, [0, 4, 6, 8, 9], [0, 3, 9, 6, 7]⟩,
  ⟨5, 0, 0, [0, 4, 6, 8, 9], [0, 3, 9, 7, 6]⟩,
  ⟨5, 0, 0, [0, 4, 6, 8, 9], [0, 4, 6, 8, 9]⟩
]

/-- Group `6` of `modelsShard2_c4`: entries `582` to `583` of `enumMode1Models` (`2` models). -/
def modelsShard2_c4_g6 : List ModelSpec := [
  ⟨5, 0, 0, [1, 4, 6, 8, 9], [0, 11, 4, 2, 6]⟩,
  ⟨5, 0, 0, [1, 4, 6, 8, 9], [0, 13, 2, 5, 7]⟩
]

/-- Chunk `4` of `modelsShard2`: entries `558` to `583` of `enumMode1Models` (`26` models), in the `7` groups `modelsShard2_c4_g0 ++ … ++ modelsShard2_c4_g6`.
The theorem `certsShard2_c4_ok` in `Cert2/Part2.lean` checks it with `checkModelList`. -/
def modelsShard2_c4 : List ModelSpec :=
  modelsShard2_c4_g0 ++ modelsShard2_c4_g1 ++ modelsShard2_c4_g2 ++ modelsShard2_c4_g3 ++ modelsShard2_c4_g4 ++ modelsShard2_c4_g5 ++ modelsShard2_c4_g6

/-- Group `0` of `modelsShard2_c5`: entries `584` to `587` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 4, 6, 8, 9], [0, 14, 1, 4, 10]⟩,
  ⟨5, 0, 0, [3, 4, 6, 8, 9], [0, 6, 8, 5, 11]⟩,
  ⟨5, 0, 0, [3, 4, 6, 8, 9], [0, 7, 9, 3, 14]⟩,
  ⟨5, 0, 0, [3, 4, 6, 8, 9], [0, 7, 10, 1, 13]⟩
]

/-- Group `1` of `modelsShard2_c5`: entries `588` to `591` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g1 : List ModelSpec := [
  ⟨5, 0, 0, [3, 4, 6, 8, 9], [0, 8, 6, 4, 13]⟩,
  ⟨5, 0, 0, [3, 5, 6, 8, 9], [0, 11, 6, 4, 15]⟩,
  ⟨5, 0, 0, [3, 5, 6, 8, 9], [0, 11, 9, 3, 12]⟩,
  ⟨5, 0, 0, [3, 5, 6, 8, 9], [0, 14, 7, 2, 15]⟩
]

/-- Group `2` of `modelsShard2_c5`: entries `592` to `595` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g2 : List ModelSpec := [
  ⟨5, 0, 0, [0, 5, 7, 8, 9], [0, 3, 8, 9, 10]⟩,
  ⟨5, 0, 0, [0, 5, 7, 8, 9], [0, 3, 10, 9, 8]⟩,
  ⟨5, 0, 0, [0, 5, 7, 8, 9], [0, 4, 7, 6, 10]⟩,
  ⟨5, 0, 0, [2, 5, 7, 8, 9], [0, 11, 12, 7, 5]⟩
]

/-- Group `3` of `modelsShard2_c5`: entries `596` to `599` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g3 : List ModelSpec := [
  ⟨5, 0, 0, [2, 5, 7, 8, 9], [0, 11, 15, 8, 1]⟩,
  ⟨5, 0, 0, [2, 5, 7, 8, 9], [0, 13, 14, 6, 1]⟩,
  ⟨5, 0, 0, [3, 5, 7, 8, 9], [0, 11, 10, 3, 12]⟩,
  ⟨5, 0, 0, [3, 5, 7, 8, 9], [0, 13, 9, 2, 12]⟩
]

/-- Group `4` of `modelsShard2_c5`: entries `600` to `603` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g4 : List ModelSpec := [
  ⟨5, 0, 0, [3, 5, 7, 8, 9], [0, 14, 6, 1, 13]⟩,
  ⟨5, 0, 0, [3, 6, 7, 8, 9], [0, 6, 7, 4, 15]⟩,
  ⟨5, 0, 0, [3, 6, 7, 8, 9], [0, 7, 6, 2, 15]⟩,
  ⟨5, 0, 0, [3, 6, 7, 8, 9], [0, 8, 7, 5, 11]⟩
]

/-- Group `5` of `modelsShard2_c5`: entries `604` to `607` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g5 : List ModelSpec := [
  ⟨5, 0, 0, [3, 6, 7, 8, 9], [0, 8, 9, 5, 14]⟩,
  ⟨5, 0, 0, [4, 6, 7, 8, 9], [0, 11, 5, 7, 8]⟩,
  ⟨5, 0, 0, [4, 6, 7, 8, 9], [0, 13, 1, 6, 10]⟩,
  ⟨5, 0, 0, [4, 6, 7, 8, 9], [0, 13, 4, 10, 6]⟩
]

/-- Group `6` of `modelsShard2_c5`: entries `608` to `611` of `enumMode1Models` (`4` models). -/
def modelsShard2_c5_g6 : List ModelSpec := [
  ⟨5, 0, 0, [4, 6, 7, 8, 9], [0, 14, 3, 8, 9]⟩,
  ⟨5, 0, 0, [1, 2, 4, 7, 10], [0, 6, 13, 9, 12]⟩,
  ⟨5, 0, 0, [1, 2, 4, 7, 10], [0, 8, 11, 10, 12]⟩,
  ⟨5, 0, 0, [1, 2, 4, 7, 10], [0, 8, 14, 6, 13]⟩
]

/-- Group `7` of `modelsShard2_c5`: entries `612` to `613` of `enumMode1Models` (`2` models). -/
def modelsShard2_c5_g7 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 4, 7, 10], [0, 11, 13, 9, 12]⟩,
  ⟨5, 0, 0, [1, 3, 4, 7, 10], [0, 11, 14, 6, 15]⟩
]

/-- Chunk `5` of `modelsShard2`: entries `584` to `613` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard2_c5_g0 ++ … ++ modelsShard2_c5_g7`.
The theorem `certsShard2_c5_ok` in `Cert2/Part2.lean` checks it with `checkModelList`. -/
def modelsShard2_c5 : List ModelSpec :=
  modelsShard2_c5_g0 ++ modelsShard2_c5_g1 ++ modelsShard2_c5_g2 ++ modelsShard2_c5_g3 ++ modelsShard2_c5_g4 ++ modelsShard2_c5_g5 ++ modelsShard2_c5_g6 ++ modelsShard2_c5_g7

/-- Group `0` of `modelsShard2_c6`: entries `614` to `617` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 4, 7, 10], [0, 13, 15, 8, 14]⟩,
  ⟨5, 0, 0, [0, 3, 5, 7, 10], [0, 3, 5, 7, 10]⟩,
  ⟨5, 0, 0, [1, 3, 5, 7, 10], [0, 11, 8, 9, 12]⟩,
  ⟨5, 0, 0, [0, 4, 6, 7, 10], [0, 3, 9, 8, 10]⟩
]

/-- Group `1` of `modelsShard2_c6`: entries `618` to `621` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g1 : List ModelSpec := [
  ⟨5, 0, 0, [0, 4, 6, 7, 10], [0, 3, 9, 10, 8]⟩,
  ⟨5, 0, 0, [0, 4, 6, 7, 10], [0, 4, 6, 7, 10]⟩,
  ⟨5, 0, 0, [1, 4, 6, 7, 10], [0, 11, 3, 10, 12]⟩,
  ⟨5, 0, 0, [1, 4, 6, 7, 10], [0, 13, 2, 9, 12]⟩
]

/-- Group `2` of `modelsShard2_c6`: entries `622` to `625` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g2 : List ModelSpec := [
  ⟨5, 0, 0, [1, 4, 6, 7, 10], [0, 14, 1, 6, 13]⟩,
  ⟨5, 0, 0, [0, 1, 7, 8, 10], [0, 1, 7, 8, 10]⟩,
  ⟨5, 0, 0, [1, 2, 7, 8, 10], [0, 6, 8, 3, 11]⟩,
  ⟨5, 0, 0, [1, 2, 7, 8, 10], [0, 7, 10, 3, 13]⟩
]

/-- Group `3` of `modelsShard2_c6`: entries `626` to `629` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g3 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 7, 8, 10], [0, 8, 6, 2, 13]⟩,
  ⟨5, 0, 0, [1, 2, 7, 8, 10], [0, 8, 10, 4, 12]⟩,
  ⟨5, 0, 0, [1, 3, 7, 8, 10], [0, 11, 6, 1, 15]⟩,
  ⟨5, 0, 0, [1, 3, 7, 8, 10], [0, 11, 9, 5, 12]⟩
]

/-- Group `4` of `modelsShard2_c6`: entries `630` to `633` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g4 : List ModelSpec := [
  ⟨5, 0, 0, [1, 3, 7, 8, 10], [0, 13, 8, 1, 14]⟩,
  ⟨5, 0, 0, [1, 3, 7, 8, 10], [0, 14, 7, 5, 15]⟩,
  ⟨5, 0, 0, [1, 4, 7, 8, 10], [0, 13, 9, 5, 12]⟩,
  ⟨5, 0, 0, [1, 5, 7, 8, 10], [0, 6, 7, 4, 11]⟩
]

/-- Group `5` of `modelsShard2_c6`: entries `634` to `637` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g5 : List ModelSpec := [
  ⟨5, 0, 0, [1, 5, 7, 8, 10], [0, 7, 6, 2, 13]⟩,
  ⟨5, 0, 0, [1, 5, 7, 8, 10], [0, 8, 9, 5, 12]⟩,
  ⟨5, 0, 0, [2, 5, 7, 8, 10], [0, 11, 12, 7, 9]⟩,
  ⟨5, 0, 0, [2, 5, 7, 8, 10], [0, 11, 15, 8, 6]⟩
]

/-- Group `6` of `modelsShard2_c6`: entries `638` to `641` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g6 : List ModelSpec := [
  ⟨5, 0, 0, [2, 5, 7, 8, 10], [0, 13, 14, 6, 8]⟩,
  ⟨5, 0, 0, [3, 5, 7, 8, 10], [0, 14, 6, 1, 4]⟩,
  ⟨5, 0, 0, [1, 6, 7, 8, 10], [0, 1, 8, 3, 11]⟩,
  ⟨5, 0, 0, [1, 6, 7, 8, 10], [0, 3, 8, 1, 14]⟩
]

/-- Group `7` of `modelsShard2_c6`: entries `642` to `645` of `enumMode1Models` (`4` models). -/
def modelsShard2_c6_g7 : List ModelSpec := [
  ⟨5, 0, 0, [5, 6, 7, 8, 10], [0, 6, 1, 13, 10]⟩,
  ⟨5, 0, 0, [5, 6, 7, 8, 10], [0, 7, 4, 15, 6]⟩,
  ⟨5, 0, 0, [5, 6, 7, 8, 10], [0, 7, 5, 11, 8]⟩,
  ⟨5, 0, 0, [5, 6, 7, 8, 10], [0, 8, 3, 14, 9]⟩
]

/-- Chunk `6` of `modelsShard2`: entries `614` to `645` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard2_c6_g0 ++ … ++ modelsShard2_c6_g7`.
The theorem `certsShard2_c6_ok` in `Cert2/Part3.lean` checks it with `checkModelList`. -/
def modelsShard2_c6 : List ModelSpec :=
  modelsShard2_c6_g0 ++ modelsShard2_c6_g1 ++ modelsShard2_c6_g2 ++ modelsShard2_c6_g3 ++ modelsShard2_c6_g4 ++ modelsShard2_c6_g5 ++ modelsShard2_c6_g6 ++ modelsShard2_c6_g7

/-- Group `0` of `modelsShard2_c7`: entries `646` to `649` of `enumMode1Models` (`4` models). -/
def modelsShard2_c7_g0 : List ModelSpec := [
  ⟨5, 0, 0, [1, 7, 8, 9, 10], [0, 6, 1, 8, 15]⟩,
  ⟨5, 0, 0, [1, 7, 8, 9, 10], [0, 7, 4, 10, 11]⟩,
  ⟨5, 0, 0, [1, 7, 8, 9, 10], [0, 8, 1, 6, 14]⟩,
  ⟨5, 0, 0, [1, 7, 8, 9, 10], [0, 8, 3, 10, 11]⟩
]

/-- Group `1` of `modelsShard2_c7`: entries `650` to `651` of `enumMode1Models` (`2` models). -/
def modelsShard2_c7_g1 : List ModelSpec := [
  ⟨5, 0, 0, [6, 7, 8, 9, 10], [0, 1, 11, 15, 4]⟩,
  ⟨5, 0, 0, [6, 7, 8, 9, 10], [0, 1, 13, 14, 3]⟩
]

/-- Chunk `7` of `modelsShard2`: entries `646` to `651` of `enumMode1Models` (`6` models), in the `2` groups `modelsShard2_c7_g0 ++ … ++ modelsShard2_c7_g1`.
The theorem `certsShard2_c7_ok` in `Cert2/Part3.lean` checks it with `checkModelList`. -/
def modelsShard2_c7 : List ModelSpec :=
  modelsShard2_c7_g0 ++ modelsShard2_c7_g1

/-- Chunk `8` of `modelsShard2`: entry `652` of `enumMode1Models` (`1` model).
The theorem `certsShard2_c8_ok` in `Cert2/Part4.lean` checks it with `checkModelList`. -/
def modelsShard2_c8 : List ModelSpec := [
  ⟨5, 0, 0, [6, 7, 8, 9, 10], [0, 3, 12, 11, 5]⟩
]

/-- Group `0` of `modelsShard2_c9`: entries `653` to `656` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g0 : List ModelSpec := [
  ⟨5, 0, 0, [6, 7, 8, 9, 10], [0, 3, 14, 13, 1]⟩,
  ⟨5, 0, 0, [6, 7, 8, 9, 10], [0, 4, 13, 12, 2]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 11], [0, 1, 3, 4, 11]⟩,
  ⟨5, 0, 0, [0, 1, 3, 4, 11], [0, 1, 4, 3, 11]⟩
]

/-- Group `1` of `modelsShard2_c9`: entries `657` to `660` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g1 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 3, 4, 11], [0, 6, 11, 13, 3]⟩,
  ⟨5, 0, 0, [1, 2, 3, 4, 11], [0, 7, 13, 11, 3]⟩,
  ⟨5, 0, 0, [1, 3, 4, 5, 11], [0, 11, 13, 8, 3]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 11], [0, 6, 13, 2, 3]⟩
]

/-- Group `2` of `modelsShard2_c9`: entries `661` to `664` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g2 : List ModelSpec := [
  ⟨5, 0, 0, [1, 2, 4, 6, 11], [0, 7, 11, 4, 3]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 11], [0, 7, 15, 5, 1]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 11], [0, 8, 11, 3, 4]⟩,
  ⟨5, 0, 0, [1, 2, 4, 6, 11], [0, 8, 14, 1, 2]⟩
]

/-- Group `3` of `modelsShard2_c9`: entries `665` to `668` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g3 : List ModelSpec := [
  ⟨5, 0, 0, [0, 2, 4, 7, 11], [0, 1, 4, 10, 12]⟩,
  ⟨5, 0, 0, [1, 2, 4, 7, 11], [0, 6, 13, 9, 3]⟩,
  ⟨5, 0, 0, [0, 3, 4, 7, 11], [0, 1, 2, 9, 14]⟩,
  ⟨5, 0, 0, [0, 3, 4, 7, 11], [0, 1, 5, 7, 15]⟩
]

/-- Group `4` of `modelsShard2_c9`: entries `669` to `672` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g4 : List ModelSpec := [
  ⟨5, 0, 0, [0, 3, 4, 7, 11], [0, 3, 2, 6, 13]⟩,
  ⟨5, 0, 0, [0, 3, 4, 7, 11], [0, 3, 4, 7, 11]⟩,
  ⟨5, 0, 0, [0, 3, 4, 7, 11], [0, 4, 3, 8, 11]⟩,
  ⟨5, 0, 0, [2, 4, 6, 7, 11], [0, 13, 2, 12, 10]⟩
]

/-- Group `5` of `modelsShard2_c9`: entries `673` to `676` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 3, 4, 8, 11], [0, 1, 2, 8, 14]⟩,
  ⟨5, 0, 0, [0, 3, 4, 8, 11], [0, 1, 5, 6, 15]⟩,
  ⟨5, 0, 0, [0, 3, 4, 8, 11], [0, 3, 2, 10, 13]⟩,
  ⟨5, 0, 0, [0, 3, 4, 8, 11], [0, 3, 4, 8, 11]⟩
]

/-- Group `6` of `modelsShard2_c9`: entries `677` to `680` of `enumMode1Models` (`4` models). -/
def modelsShard2_c9_g6 : List ModelSpec := [
  ⟨5, 0, 0, [0, 3, 4, 8, 11], [0, 4, 3, 7, 11]⟩,
  ⟨5, 0, 0, [0, 3, 5, 8, 11], [0, 1, 4, 6, 15]⟩,
  ⟨5, 0, 0, [0, 3, 5, 8, 11], [0, 3, 1, 10, 13]⟩,
  ⟨5, 0, 0, [0, 3, 5, 8, 11], [0, 3, 5, 8, 11]⟩
]

/-- Group `7` of `modelsShard2_c9`: entries `681` to `682` of `enumMode1Models` (`2` models). -/
def modelsShard2_c9_g7 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 5, 8, 11], [0, 7, 11, 8, 10]⟩,
  ⟨5, 0, 0, [2, 3, 5, 8, 11], [0, 8, 11, 7, 10]⟩
]

/-- Chunk `9` of `modelsShard2`: entries `653` to `682` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard2_c9_g0 ++ … ++ modelsShard2_c9_g7`.
The theorem `certsShard2_c9_ok` in `Cert2/Part5.lean` checks it with `checkModelList`. -/
def modelsShard2_c9 : List ModelSpec :=
  modelsShard2_c9_g0 ++ modelsShard2_c9_g1 ++ modelsShard2_c9_g2 ++ modelsShard2_c9_g3 ++ modelsShard2_c9_g4 ++ modelsShard2_c9_g5 ++ modelsShard2_c9_g6 ++ modelsShard2_c9_g7

/-- Group `0` of `modelsShard2_c10`: entries `683` to `686` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g0 : List ModelSpec := [
  ⟨5, 0, 0, [2, 3, 5, 8, 11], [0, 8, 14, 9, 6]⟩,
  ⟨5, 0, 0, [0, 4, 6, 8, 11], [0, 1, 10, 7, 15]⟩,
  ⟨5, 0, 0, [0, 4, 6, 8, 11], [0, 3, 9, 7, 11]⟩,
  ⟨5, 0, 0, [0, 4, 6, 8, 11], [0, 4, 6, 8, 11]⟩
]

/-- Group `1` of `modelsShard2_c10`: entries `687` to `690` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g1 : List ModelSpec := [
  ⟨5, 0, 0, [1, 4, 6, 8, 11], [0, 13, 2, 5, 3]⟩,
  ⟨5, 0, 0, [1, 4, 6, 8, 11], [0, 13, 3, 5, 2]⟩,
  ⟨5, 0, 0, [1, 4, 6, 8, 11], [0, 14, 1, 4, 2]⟩,
  ⟨5, 0, 0, [2, 4, 6, 8, 11], [0, 11, 3, 9, 7]⟩
]

/-- Group `2` of `modelsShard2_c10`: entries `691` to `694` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g2 : List ModelSpec := [
  ⟨5, 0, 0, [2, 4, 6, 8, 11], [0, 11, 4, 6, 8]⟩,
  ⟨5, 0, 0, [2, 4, 6, 8, 11], [0, 13, 2, 7, 10]⟩,
  ⟨5, 0, 0, [3, 5, 7, 8, 11], [0, 11, 10, 4, 12]⟩,
  ⟨5, 0, 0, [3, 5, 7, 8, 11], [0, 13, 9, 2, 14]⟩
]

/-- Group `3` of `modelsShard2_c10`: entries `695` to `698` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g3 : List ModelSpec := [
  ⟨5, 0, 0, [3, 5, 7, 8, 11], [0, 14, 6, 1, 15]⟩,
  ⟨5, 0, 0, [0, 3, 7, 9, 11], [0, 1, 7, 10, 15]⟩,
  ⟨5, 0, 0, [0, 3, 7, 9, 11], [0, 3, 7, 9, 11]⟩,
  ⟨5, 0, 0, [0, 3, 7, 9, 11], [0, 4, 8, 6, 11]⟩
]

/-- Group `4` of `modelsShard2_c10`: entries `699` to `702` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g4 : List ModelSpec := [
  ⟨5, 0, 0, [3, 5, 7, 9, 11], [0, 13, 9, 12, 14]⟩,
  ⟨5, 0, 0, [3, 5, 7, 9, 11], [0, 13, 9, 14, 12]⟩,
  ⟨5, 0, 0, [3, 5, 7, 9, 11], [0, 14, 6, 13, 15]⟩,
  ⟨5, 0, 0, [0, 1, 4, 11, 12], [0, 1, 4, 11, 12]⟩
]

/-- Group `5` of `modelsShard2_c10`: entries `703` to `706` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g5 : List ModelSpec := [
  ⟨5, 0, 0, [0, 1, 4, 11, 12], [0, 3, 1, 14, 15]⟩,
  ⟨5, 0, 0, [0, 1, 4, 11, 12], [0, 4, 1, 15, 14]⟩,
  ⟨5, 0, 0, [0, 4, 6, 11, 12], [0, 1, 10, 14, 15]⟩,
  ⟨5, 0, 0, [0, 4, 6, 11, 12], [0, 1, 10, 15, 14]⟩
]

/-- Group `6` of `modelsShard2_c10`: entries `707` to `710` of `enumMode1Models` (`4` models). -/
def modelsShard2_c10_g6 : List ModelSpec := [
  ⟨5, 0, 0, [0, 4, 6, 11, 12], [0, 4, 6, 11, 12]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 5], [0, 1, 5, 4, 3, 2]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 5], [0, 3, 2, 1, 5, 4]⟩
]

/-- Chunk `10` of `modelsShard2`: entries `683` to `710` of `enumMode1Models` (`28` models), in the `7` groups `modelsShard2_c10_g0 ++ … ++ modelsShard2_c10_g6`.
The theorem `certsShard2_c10_ok` in `Cert2/Part5.lean` checks it with `checkModelList`. -/
def modelsShard2_c10 : List ModelSpec :=
  modelsShard2_c10_g0 ++ modelsShard2_c10_g1 ++ modelsShard2_c10_g2 ++ modelsShard2_c10_g3 ++ modelsShard2_c10_g4 ++ modelsShard2_c10_g5 ++ modelsShard2_c10_g6

/-- Group `0` of `modelsShard2_c11`: entries `711` to `714` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 5], [0, 3, 4, 5, 1, 2]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 5], [0, 4, 3, 2, 1, 5]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 6], [0, 3, 4, 5, 1, 10]⟩
]

/-- Group `1` of `modelsShard2_c11`: entries `715` to `718` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 6], [0, 4, 3, 2, 1, 10]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 6], [0, 1, 2, 3, 5, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 6], [0, 3, 4, 5, 2, 10]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 6], [0, 4, 3, 2, 5, 10]⟩
]

/-- Group `2` of `modelsShard2_c11`: entries `719` to `722` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 6], [0, 3, 5, 1, 2, 10]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 6], [0, 4, 1, 2, 3, 7]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 6], [0, 6, 11, 13, 8, 2]⟩
]

/-- Group `3` of `modelsShard2_c11`: entries `723` to `726` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g3 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 6], [0, 7, 13, 15, 10, 5]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 6], [0, 7, 14, 11, 9, 4]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 7], [0, 1, 2, 3, 4, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 7], [0, 3, 2, 1, 5, 7]⟩
]

/-- Group `4` of `modelsShard2_c11`: entries `727` to `730` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 7], [0, 3, 4, 5, 1, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 7], [0, 1, 2, 3, 5, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 7], [0, 3, 2, 1, 4, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 7], [0, 3, 4, 5, 2, 6]⟩
]

/-- Group `5` of `modelsShard2_c11`: entries `731` to `734` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 4, 5, 7], [0, 1, 2, 4, 5, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 5, 7], [0, 3, 2, 5, 4, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 5, 7], [0, 3, 4, 1, 2, 6]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 7], [0, 1, 3, 4, 5, 7]⟩
]

/-- Group `6` of `modelsShard2_c11`: entries `735` to `738` of `enumMode1Models` (`4` models). -/
def modelsShard2_c11_g6 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 7], [0, 3, 1, 5, 4, 7]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 7], [0, 3, 5, 1, 2, 6]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 10]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 5, 7], [0, 1, 5, 4, 3, 10]⟩
]

/-- Group `7` of `modelsShard2_c11`: entries `739` to `741` of `enumMode1Models` (`3` models). -/
def modelsShard2_c11_g7 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 3, 4, 5, 7], [0, 4, 3, 2, 1, 6]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 7], [0, 6, 11, 13, 8, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 7], [0, 7, 14, 11, 9, 10]⟩
]

/-- Chunk `11` of `modelsShard2`: entries `711` to `741` of `enumMode1Models` (`31` models), in the `8` groups `modelsShard2_c11_g0 ++ … ++ modelsShard2_c11_g7`.
The theorem `certsShard2_c11_ok` in `Cert2/Part6.lean` checks it with `checkModelList`. -/
def modelsShard2_c11 : List ModelSpec :=
  modelsShard2_c11_g0 ++ modelsShard2_c11_g1 ++ modelsShard2_c11_g2 ++ modelsShard2_c11_g3 ++ modelsShard2_c11_g4 ++ modelsShard2_c11_g5 ++ modelsShard2_c11_g6 ++ modelsShard2_c11_g7

/-- Group `0` of `modelsShard2_c12`: entries `742` to `745` of `enumMode1Models` (`4` models). -/
def modelsShard2_c12_g0 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 7], [0, 8, 12, 14, 10, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 6, 7], [0, 1, 2, 3, 6, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 6, 7], [0, 3, 4, 5, 10, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 7], [0, 1, 2, 4, 6, 7]⟩
]

/-- Group `1` of `modelsShard2_c12`: entries `746` to `749` of `enumMode1Models` (`4` models). -/
def modelsShard2_c12_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 7], [0, 3, 4, 1, 10, 6]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 6, 7], [0, 1, 3, 4, 6, 7]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 6, 7], [0, 3, 5, 1, 10, 6]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 6, 7], [0, 1, 5, 4, 6, 10]⟩
]

/-- Group `2` of `modelsShard2_c12`: entries `750` to `753` of `enumMode1Models` (`4` models). -/
def modelsShard2_c12_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 3, 4, 6, 7], [0, 3, 4, 5, 8, 9]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 6, 7], [0, 4, 3, 2, 7, 6]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 6, 7], [0, 6, 11, 13, 2, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 6, 7], [0, 7, 14, 11, 4, 10]⟩
]

/-- Group `3` of `modelsShard2_c12`: entries `754` to `757` of `enumMode1Models` (`4` models). -/
def modelsShard2_c12_g3 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 4, 6, 7], [0, 8, 12, 14, 1, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 5, 6, 7], [0, 1, 2, 5, 6, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 5, 6, 7], [0, 3, 4, 2, 10, 6]⟩,
  ⟨6, 0, 0, [0, 1, 2, 5, 6, 7], [0, 4, 3, 5, 10, 9]⟩
]

/-- Group `4` of `modelsShard2_c12`: entries `758` to `761` of `enumMode1Models` (`4` models). -/
def modelsShard2_c12_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 5, 6, 7], [0, 1, 3, 5, 6, 7]⟩,
  ⟨6, 0, 0, [0, 1, 3, 5, 6, 7], [0, 1, 4, 2, 8, 9]⟩,
  ⟨6, 0, 0, [0, 1, 3, 5, 6, 7], [0, 3, 5, 2, 10, 6]⟩,
  ⟨6, 0, 0, [0, 2, 3, 5, 6, 7], [0, 1, 5, 3, 6, 10]⟩
]

/-- Group `5` of `modelsShard2_c12`: entries `762` to `765` of `enumMode1Models` (`4` models). -/
def modelsShard2_c12_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 3, 5, 6, 7], [0, 4, 3, 1, 7, 6]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 6, 7], [0, 6, 11, 8, 2, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 6, 7], [0, 7, 14, 9, 4, 10]⟩,
  ⟨6, 0, 0, [0, 1, 4, 5, 6, 7], [0, 1, 4, 5, 6, 7]⟩
]

/-- Group `6` of `modelsShard2_c12`: entries `766` to `768` of `enumMode1Models` (`3` models). -/
def modelsShard2_c12_g6 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 5, 6, 7], [0, 3, 1, 2, 10, 6]⟩,
  ⟨6, 0, 0, [0, 1, 4, 5, 6, 7], [0, 3, 5, 4, 8, 7]⟩,
  ⟨6, 0, 0, [0, 2, 4, 5, 6, 7], [0, 1, 4, 3, 6, 10]⟩
]

/-- Chunk `12` of `modelsShard2`: entries `742` to `768` of `enumMode1Models` (`27` models), in the `7` groups `modelsShard2_c12_g0 ++ … ++ modelsShard2_c12_g6`.
The theorem `certsShard2_c12_ok` in `Cert2/Part6.lean` checks it with `checkModelList`. -/
def modelsShard2_c12 : List ModelSpec :=
  modelsShard2_c12_g0 ++ modelsShard2_c12_g1 ++ modelsShard2_c12_g2 ++ modelsShard2_c12_g3 ++ modelsShard2_c12_g4 ++ modelsShard2_c12_g5 ++ modelsShard2_c12_g6

/-- Group `0` of `modelsShard2_c13`: entries `769` to `772` of `enumMode1Models` (`4` models). -/
def modelsShard2_c13_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 4, 5, 6, 7], [0, 4, 1, 2, 10, 6]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 6, 7], [0, 6, 13, 8, 2, 9]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 6, 7], [0, 7, 11, 9, 4, 10]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 6, 7], [0, 8, 11, 6, 3, 10]⟩
]

/-- Group `1` of `modelsShard2_c13`: entries `773` to `776` of `enumMode1Models` (`4` models). -/
def modelsShard2_c13_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 6, 7], [0, 3, 2, 1, 7, 6]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 6, 7], [0, 3, 4, 5, 6, 7]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 6, 7], [0, 11, 13, 8, 2, 9]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 6, 7], [0, 14, 11, 9, 4, 10]⟩
]

/-- Group `2` of `modelsShard2_c13`: entries `777` to `780` of `enumMode1Models` (`4` models). -/
def modelsShard2_c13_g2 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 4, 5, 6, 7], [0, 7, 13, 15, 3, 14]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 6, 7], [0, 8, 12, 14, 4, 13]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 6, 7], [0, 8, 13, 11, 2, 12]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 8], [0, 1, 2, 3, 4, 8]⟩
]

/-- Group `3` of `modelsShard2_c13`: entries `781` to `784` of `enumMode1Models` (`4` models). -/
def modelsShard2_c13_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 3, 5, 8], [0, 1, 2, 3, 5, 8]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 5, 8], [0, 1, 2, 4, 5, 8]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 8], [0, 1, 3, 4, 5, 8]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 5, 8], [0, 1, 5, 4, 3, 9]⟩
]

/-- Group `4` of `modelsShard2_c13`: entries `785` to `788` of `enumMode1Models` (`4` models). -/
def modelsShard2_c13_g4 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 8], [0, 6, 11, 13, 8, 5]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 6, 8], [0, 1, 2, 3, 6, 8]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 8], [0, 1, 2, 4, 6, 8]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 8], [0, 4, 3, 1, 10, 7]⟩
]

/-- Group `5` of `modelsShard2_c13`: entries `789` to `791` of `enumMode1Models` (`3` models). -/
def modelsShard2_c13_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 6, 8], [0, 1, 3, 4, 6, 8]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 6, 8], [0, 1, 5, 4, 6, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 6, 8], [0, 6, 11, 13, 2, 5]⟩
]

/-- Chunk `13` of `modelsShard2`: entries `769` to `791` of `enumMode1Models` (`23` models), in the `6` groups `modelsShard2_c13_g0 ++ … ++ modelsShard2_c13_g5`.
The theorem `certsShard2_c13_ok` in `Cert2/Part6.lean` checks it with `checkModelList`. -/
def modelsShard2_c13 : List ModelSpec :=
  modelsShard2_c13_g0 ++ modelsShard2_c13_g1 ++ modelsShard2_c13_g2 ++ modelsShard2_c13_g3 ++ modelsShard2_c13_g4 ++ modelsShard2_c13_g5

/-- Group `0` of `modelsShard2_c14`: entries `792` to `795` of `enumMode1Models` (`4` models). -/
def modelsShard2_c14_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 5, 6, 8], [0, 1, 2, 5, 6, 8]⟩,
  ⟨6, 0, 0, [0, 1, 3, 5, 6, 8], [0, 1, 3, 5, 6, 8]⟩,
  ⟨6, 0, 0, [0, 2, 3, 5, 6, 8], [0, 1, 5, 3, 6, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 6, 8], [0, 6, 11, 8, 2, 5]⟩
]

/-- Group `1` of `modelsShard2_c14`: entries `796` to `799` of `enumMode1Models` (`4` models). -/
def modelsShard2_c14_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 5, 6, 8], [0, 1, 4, 5, 6, 8]⟩,
  ⟨6, 0, 0, [0, 2, 4, 5, 6, 8], [0, 1, 4, 3, 6, 9]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 6, 8], [0, 6, 13, 8, 2, 5]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 6, 8], [0, 11, 13, 8, 2, 5]⟩
]

/-- Group `2` of `modelsShard2_c14`: entries `800` to `803` of `enumMode1Models` (`4` models). -/
def modelsShard2_c14_g2 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 4, 5, 6, 8], [0, 8, 13, 11, 2, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 7, 8], [0, 1, 2, 3, 7, 8]⟩,
  ⟨6, 0, 0, [0, 1, 2, 3, 7, 8], [0, 3, 2, 1, 7, 8]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 7, 8], [0, 1, 2, 4, 7, 8]⟩
]

/-- Group `3` of `modelsShard2_c14`: entries `804` to `807` of `enumMode1Models` (`4` models). -/
def modelsShard2_c14_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 7, 8], [0, 1, 3, 4, 7, 8]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 7, 8], [0, 1, 5, 4, 10, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 7, 8], [0, 6, 11, 13, 9, 5]⟩,
  ⟨6, 0, 0, [0, 1, 2, 5, 7, 8], [0, 1, 2, 5, 7, 8]⟩
]

/-- Group `4` of `modelsShard2_c14`: entries `808` to `811` of `enumMode1Models` (`4` models). -/
def modelsShard2_c14_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 5, 7, 8], [0, 1, 3, 5, 7, 8]⟩,
  ⟨6, 0, 0, [0, 2, 3, 5, 7, 8], [0, 1, 5, 3, 10, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 7, 8], [0, 6, 11, 8, 9, 5]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 7, 8], [0, 7, 14, 9, 10, 3]⟩
]

/-- Chunk `14` of `modelsShard2`: entries `792` to `811` of `enumMode1Models` (`20` models), in the `5` groups `modelsShard2_c14_g0 ++ … ++ modelsShard2_c14_g4`.
The theorem `certsShard2_c14_ok` in `Cert2/Part7.lean` checks it with `checkModelList`. -/
def modelsShard2_c14 : List ModelSpec :=
  modelsShard2_c14_g0 ++ modelsShard2_c14_g1 ++ modelsShard2_c14_g2 ++ modelsShard2_c14_g3 ++ modelsShard2_c14_g4

/-- Group `0` of `modelsShard2_c15`: entries `812` to `815` of `enumMode1Models` (`4` models). -/
def modelsShard2_c15_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 5, 7, 8], [0, 1, 4, 5, 7, 8]⟩,
  ⟨6, 0, 0, [0, 2, 4, 5, 7, 8], [0, 1, 4, 3, 10, 9]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 7, 8], [0, 6, 13, 8, 9, 5]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 7, 8], [0, 8, 13, 11, 12, 7]⟩
]

/-- Group `1` of `modelsShard2_c15`: entries `816` to `819` of `enumMode1Models` (`4` models). -/
def modelsShard2_c15_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 6, 7, 8], [0, 1, 3, 6, 7, 8]⟩,
  ⟨6, 0, 0, [0, 2, 3, 6, 7, 8], [0, 1, 5, 6, 10, 9]⟩,
  ⟨6, 0, 0, [1, 2, 3, 6, 7, 8], [0, 6, 11, 2, 9, 5]⟩,
  ⟨6, 0, 0, [0, 2, 4, 6, 7, 8], [0, 1, 4, 6, 10, 9]⟩
]

/-- Group `2` of `modelsShard2_c15`: entries `820` to `823` of `enumMode1Models` (`4` models). -/
def modelsShard2_c15_g2 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 4, 6, 7, 8], [0, 6, 13, 2, 9, 5]⟩,
  ⟨6, 0, 0, [2, 3, 4, 6, 7, 8], [0, 8, 13, 2, 12, 7]⟩,
  ⟨6, 0, 0, [0, 2, 5, 6, 7, 8], [0, 1, 3, 6, 10, 9]⟩,
  ⟨6, 0, 0, [1, 2, 5, 6, 7, 8], [0, 6, 8, 2, 9, 5]⟩
]

/-- Group `3` of `modelsShard2_c15`: entries `824` to `826` of `enumMode1Models` (`3` models). -/
def modelsShard2_c15_g3 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 5, 6, 7, 8], [0, 8, 11, 2, 12, 7]⟩,
  ⟨6, 0, 0, [2, 4, 5, 6, 7, 8], [0, 13, 11, 2, 12, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 7, 9], [0, 1, 2, 4, 7, 9]⟩
]

/-- Chunk `15` of `modelsShard2`: entries `812` to `826` of `enumMode1Models` (`15` models), in the `4` groups `modelsShard2_c15_g0 ++ … ++ modelsShard2_c15_g3`.
The theorem `certsShard2_c15_ok` in `Cert2/Part7.lean` checks it with `checkModelList`. -/
def modelsShard2_c15 : List ModelSpec :=
  modelsShard2_c15_g0 ++ modelsShard2_c15_g1 ++ modelsShard2_c15_g2 ++ modelsShard2_c15_g3

/-- Group `0` of `modelsShard2_c16`: entries `827` to `830` of `enumMode1Models` (`4` models). -/
def modelsShard2_c16_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 7, 9], [0, 1, 3, 4, 7, 9]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 7, 9], [0, 1, 5, 4, 10, 8]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 7, 9], [0, 6, 11, 13, 9, 7]⟩,
  ⟨6, 0, 0, [0, 1, 2, 5, 7, 9], [0, 1, 2, 5, 7, 9]⟩
]

/-- Group `1` of `modelsShard2_c16`: entries `831` to `834` of `enumMode1Models` (`4` models). -/
def modelsShard2_c16_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 5, 7, 9], [0, 1, 3, 5, 7, 9]⟩,
  ⟨6, 0, 0, [0, 2, 3, 5, 7, 9], [0, 1, 5, 3, 10, 8]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 7, 9], [0, 6, 11, 8, 9, 7]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 7, 9], [0, 7, 14, 9, 10, 8]⟩
]

/-- Group `2` of `modelsShard2_c16`: entries `835` to `838` of `enumMode1Models` (`4` models). -/
def modelsShard2_c16_g2 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 5, 7, 9], [0, 8, 12, 10, 6, 9]⟩,
  ⟨6, 0, 0, [0, 1, 4, 5, 7, 9], [0, 1, 4, 5, 7, 9]⟩,
  ⟨6, 0, 0, [0, 2, 4, 5, 7, 9], [0, 1, 4, 3, 10, 8]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 7, 9], [0, 6, 13, 8, 9, 7]⟩
]

/-- Group `3` of `modelsShard2_c16`: entry `839` of `enumMode1Models` (`1` model). -/
def modelsShard2_c16_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 7, 9], [0, 1, 5, 4, 7, 10]⟩
]

/-- Chunk `16` of `modelsShard2`: entries `827` to `839` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard2_c16_g0 ++ … ++ modelsShard2_c16_g3`.
The theorem `certsShard2_c16_ok` in `Cert2/Part7.lean` checks it with `checkModelList`. -/
def modelsShard2_c16 : List ModelSpec :=
  modelsShard2_c16_g0 ++ modelsShard2_c16_g1 ++ modelsShard2_c16_g2 ++ modelsShard2_c16_g3

/-- Group `0` of `modelsShard2_c17`: entries `840` to `843` of `enumMode1Models` (`4` models). -/
def modelsShard2_c17_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 7, 9], [0, 3, 4, 5, 7, 9]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 7, 9], [0, 11, 13, 8, 9, 7]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 7, 9], [0, 8, 13, 11, 12, 5]⟩,
  ⟨6, 0, 0, [0, 1, 2, 6, 7, 9], [0, 1, 2, 6, 7, 9]⟩
]

/-- Group `1` of `modelsShard2_c17`: entries `844` to `847` of `enumMode1Models` (`4` models). -/
def modelsShard2_c17_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 6, 7, 9], [0, 1, 3, 6, 7, 9]⟩,
  ⟨6, 0, 0, [0, 2, 3, 6, 7, 9], [0, 1, 5, 6, 10, 8]⟩,
  ⟨6, 0, 0, [1, 2, 3, 6, 7, 9], [0, 6, 11, 2, 9, 7]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 7, 9], [0, 1, 4, 6, 7, 9]⟩
]

/-- Group `2` of `modelsShard2_c17`: entries `848` to `851` of `enumMode1Models` (`4` models). -/
def modelsShard2_c17_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 4, 6, 7, 9], [0, 1, 4, 6, 10, 8]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 7, 9], [0, 6, 13, 2, 9, 7]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 9], [0, 3, 4, 6, 7, 9]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 9], [0, 4, 3, 9, 8, 6]⟩
]

/-- Group `3` of `modelsShard2_c17`: entries `852` to `855` of `enumMode1Models` (`4` models). -/
def modelsShard2_c17_g3 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 4, 6, 7, 9], [0, 11, 13, 2, 9, 7]⟩,
  ⟨6, 0, 0, [2, 3, 4, 6, 7, 9], [0, 8, 13, 2, 12, 5]⟩,
  ⟨6, 0, 0, [0, 2, 5, 6, 7, 9], [0, 1, 3, 6, 10, 8]⟩,
  ⟨6, 0, 0, [1, 2, 5, 6, 7, 9], [0, 6, 8, 2, 9, 7]⟩
]

/-- Group `4` of `modelsShard2_c17`: entry `856` of `enumMode1Models` (`1` model). -/
def modelsShard2_c17_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 5, 6, 7, 9], [0, 3, 5, 6, 7, 9]⟩
]

/-- Chunk `17` of `modelsShard2`: entries `840` to `856` of `enumMode1Models` (`17` models), in the `5` groups `modelsShard2_c17_g0 ++ … ++ modelsShard2_c17_g4`.
The theorem `certsShard2_c17_ok` in `Cert2/Part7.lean` checks it with `checkModelList`. -/
def modelsShard2_c17 : List ModelSpec :=
  modelsShard2_c17_g0 ++ modelsShard2_c17_g1 ++ modelsShard2_c17_g2 ++ modelsShard2_c17_g3 ++ modelsShard2_c17_g4

/-- Group `0` of `modelsShard2_c18`: entries `857` to `860` of `enumMode1Models` (`4` models). -/
def modelsShard2_c18_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 5, 6, 7, 9], [0, 4, 1, 9, 8, 6]⟩,
  ⟨6, 0, 0, [1, 3, 5, 6, 7, 9], [0, 11, 8, 2, 9, 7]⟩,
  ⟨6, 0, 0, [2, 3, 5, 6, 7, 9], [0, 8, 11, 2, 12, 5]⟩,
  ⟨6, 0, 0, [0, 4, 5, 6, 7, 9], [0, 3, 4, 9, 10, 7]⟩
]

/-- Group `1` of `modelsShard2_c18`: entries `861` to `863` of `enumMode1Models` (`3` models). -/
def modelsShard2_c18_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 4, 5, 6, 7, 9], [0, 4, 3, 6, 10, 8]⟩,
  ⟨6, 0, 0, [1, 4, 5, 6, 7, 9], [0, 13, 8, 2, 9, 7]⟩,
  ⟨6, 0, 0, [2, 4, 5, 6, 7, 9], [0, 13, 11, 2, 12, 5]⟩
]

/-- Chunk `18` of `modelsShard2`: entries `857` to `863` of `enumMode1Models` (`7` models), in the `2` groups `modelsShard2_c18_g0 ++ … ++ modelsShard2_c18_g1`.
The theorem `certsShard2_c18_ok` in `Cert2/Part7.lean` checks it with `checkModelList`. -/
def modelsShard2_c18 : List ModelSpec :=
  modelsShard2_c18_g0 ++ modelsShard2_c18_g1

/-- Shard `2` of the model list: entries `439` to `863` of `enumMode1Models` (`425` models),
in the `19` chunks `modelsShard2_c0 ++ … ++ modelsShard2_c18`; `certsShard2_valid` in
`Cert2.lean` proves `∃ ts, checkModelList modelsShard2 ts = true`. -/
def modelsShard2 : List ModelSpec :=
  modelsShard2_c0 ++ modelsShard2_c1 ++ modelsShard2_c2 ++ modelsShard2_c3 ++ modelsShard2_c4 ++ modelsShard2_c5 ++ modelsShard2_c6 ++ modelsShard2_c7 ++ modelsShard2_c8 ++ modelsShard2_c9 ++ modelsShard2_c10 ++ modelsShard2_c11 ++ modelsShard2_c12 ++ modelsShard2_c13 ++ modelsShard2_c14 ++ modelsShard2_c15 ++ modelsShard2_c16 ++ modelsShard2_c17 ++ modelsShard2_c18

/-- Group `0` of `modelsShard3_c0`: entries `864` to `867` of `enumMode1Models` (`4` models). -/
def modelsShard3_c0_g0 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 6, 7, 9], [0, 6, 11, 9, 10, 12]⟩,
  ⟨6, 0, 0, [3, 4, 5, 6, 7, 9], [0, 7, 14, 10, 6, 13]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 8, 9], [0, 1, 2, 4, 8, 9]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 8, 9], [0, 1, 5, 3, 6, 7]⟩
]

/-- Group `1` of `modelsShard3_c0`: entries `868` to `871` of `enumMode1Models` (`4` models). -/
def modelsShard3_c0_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 4, 8, 9], [0, 3, 2, 5, 10, 6]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 8, 9], [0, 1, 3, 4, 8, 9]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 8, 9], [0, 1, 5, 4, 9, 8]⟩,
  ⟨6, 0, 0, [0, 1, 3, 5, 8, 9], [0, 1, 3, 5, 8, 9]⟩
]

/-- Group `2` of `modelsShard3_c0`: entries `872` to `875` of `enumMode1Models` (`4` models). -/
def modelsShard3_c0_g2 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 5, 8, 9], [0, 6, 11, 8, 5, 7]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 8, 9], [0, 7, 13, 10, 1, 6]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 8, 9], [0, 7, 14, 9, 3, 8]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 8, 9], [0, 1, 5, 4, 6, 10]⟩
]

/-- Group `3` of `modelsShard3_c0`: entries `876` to `879` of `enumMode1Models` (`4` models). -/
def modelsShard3_c0_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 8, 9], [0, 3, 4, 5, 8, 9]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 8, 9], [0, 4, 3, 2, 7, 6]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 8, 9], [0, 11, 13, 8, 5, 7]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 8, 9], [0, 1, 4, 6, 8, 9]⟩
]

/-- Group `4` of `modelsShard3_c0`: entries `880` to `883` of `enumMode1Models` (`4` models). -/
def modelsShard3_c0_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 6, 8, 9], [0, 3, 5, 8, 10, 6]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 8, 9], [0, 6, 13, 2, 5, 7]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 8, 9], [0, 3, 4, 6, 8, 9]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 8, 9], [0, 4, 3, 9, 7, 6]⟩
]

/-- Group `5` of `modelsShard3_c0`: entry `884` of `enumMode1Models` (`1` model). -/
def modelsShard3_c0_g5 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 4, 6, 8, 9], [0, 11, 13, 2, 5, 7]⟩
]

/-- Chunk `0` of `modelsShard3`: entries `864` to `884` of `enumMode1Models` (`21` models), in the `6` groups `modelsShard3_c0_g0 ++ … ++ modelsShard3_c0_g5`.
The theorem `certsShard3_c0_ok` in `Cert3/Part0.lean` checks it with `checkModelList`. -/
def modelsShard3_c0 : List ModelSpec :=
  modelsShard3_c0_g0 ++ modelsShard3_c0_g1 ++ modelsShard3_c0_g2 ++ modelsShard3_c0_g3 ++ modelsShard3_c0_g4 ++ modelsShard3_c0_g5

/-- Group `0` of `modelsShard3_c1`: entries `885` to `888` of `enumMode1Models` (`4` models). -/
def modelsShard3_c1_g0 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 4, 6, 8, 9], [0, 8, 13, 2, 7, 5]⟩,
  ⟨6, 0, 0, [0, 3, 5, 6, 8, 9], [0, 3, 5, 6, 8, 9]⟩,
  ⟨6, 0, 0, [1, 3, 5, 6, 8, 9], [0, 11, 8, 2, 5, 7]⟩,
  ⟨6, 0, 0, [3, 4, 5, 6, 8, 9], [0, 6, 11, 9, 3, 12]⟩
]

/-- Group `1` of `modelsShard3_c1`: entries `889` to `892` of `enumMode1Models` (`4` models). -/
def modelsShard3_c1_g1 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 6, 8, 9], [0, 7, 14, 10, 1, 13]⟩,
  ⟨6, 0, 0, [3, 4, 5, 6, 8, 9], [0, 8, 12, 6, 4, 13]⟩,
  ⟨6, 0, 0, [0, 2, 4, 7, 8, 9], [0, 1, 4, 10, 9, 8]⟩,
  ⟨6, 0, 0, [0, 1, 5, 7, 8, 9], [0, 1, 5, 7, 8, 9]⟩
]

/-- Group `2` of `modelsShard3_c1`: entries `893` to `896` of `enumMode1Models` (`4` models). -/
def modelsShard3_c1_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 5, 7, 8, 9], [0, 1, 5, 9, 8, 7]⟩,
  ⟨6, 0, 0, [0, 2, 5, 7, 8, 9], [0, 1, 3, 10, 9, 8]⟩,
  ⟨6, 0, 0, [1, 2, 5, 7, 8, 9], [0, 6, 8, 9, 5, 7]⟩,
  ⟨6, 0, 0, [1, 2, 5, 7, 8, 9], [0, 7, 9, 10, 3, 8]⟩
]

/-- Group `3` of `modelsShard3_c1`: entries `897` to `900` of `enumMode1Models` (`4` models). -/
def modelsShard3_c1_g3 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 5, 7, 8, 9], [0, 8, 6, 10, 4, 7]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 8, 9], [0, 1, 4, 7, 6, 10]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 8, 9], [0, 3, 5, 7, 8, 9]⟩,
  ⟨6, 0, 0, [1, 3, 5, 7, 8, 9], [0, 11, 8, 9, 5, 7]⟩
]

/-- Group `4` of `modelsShard3_c1`: entries `901` to `904` of `enumMode1Models` (`4` models). -/
def modelsShard3_c1_g4 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 5, 7, 8, 9], [0, 13, 6, 7, 4, 10]⟩,
  ⟨6, 0, 0, [1, 3, 5, 7, 8, 9], [0, 14, 8, 7, 5, 9]⟩,
  ⟨6, 0, 0, [2, 3, 5, 7, 8, 9], [0, 7, 15, 14, 6, 2]⟩,
  ⟨6, 0, 0, [2, 3, 5, 7, 8, 9], [0, 8, 11, 12, 7, 5]⟩
]

/-- Group `5` of `modelsShard3_c1`: entries `905` to `908` of `enumMode1Models` (`4` models). -/
def modelsShard3_c1_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 4, 5, 7, 8, 9], [0, 3, 4, 10, 6, 7]⟩,
  ⟨6, 0, 0, [0, 4, 5, 7, 8, 9], [0, 4, 3, 10, 9, 8]⟩,
  ⟨6, 0, 0, [1, 4, 5, 7, 8, 9], [0, 13, 8, 9, 5, 7]⟩,
  ⟨6, 0, 0, [2, 4, 5, 7, 8, 9], [0, 13, 11, 12, 7, 5]⟩
]

/-- Group `6` of `modelsShard3_c1`: entry `909` of `enumMode1Models` (`1` model). -/
def modelsShard3_c1_g6 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 7, 8, 9], [0, 6, 11, 10, 3, 12]⟩
]

/-- Chunk `1` of `modelsShard3`: entries `885` to `909` of `enumMode1Models` (`25` models), in the `7` groups `modelsShard3_c1_g0 ++ … ++ modelsShard3_c1_g6`.
The theorem `certsShard3_c1_ok` in `Cert3/Part0.lean` checks it with `checkModelList`. -/
def modelsShard3_c1 : List ModelSpec :=
  modelsShard3_c1_g0 ++ modelsShard3_c1_g1 ++ modelsShard3_c1_g2 ++ modelsShard3_c1_g3 ++ modelsShard3_c1_g4 ++ modelsShard3_c1_g5 ++ modelsShard3_c1_g6

/-- Group `0` of `modelsShard3_c2`: entries `910` to `913` of `enumMode1Models` (`4` models). -/
def modelsShard3_c2_g0 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 7, 8, 9], [0, 7, 14, 6, 1, 13]⟩,
  ⟨6, 0, 0, [3, 4, 5, 7, 8, 9], [0, 8, 13, 9, 2, 12]⟩,
  ⟨6, 0, 0, [0, 3, 6, 7, 8, 9], [0, 3, 6, 7, 8, 9]⟩,
  ⟨6, 0, 0, [0, 3, 6, 7, 8, 9], [0, 3, 7, 6, 10, 9]⟩
]

/-- Group `1` of `modelsShard3_c2`: entries `914` to `917` of `enumMode1Models` (`4` models). -/
def modelsShard3_c2_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 6, 7, 8, 9], [0, 4, 8, 9, 10, 6]⟩,
  ⟨6, 0, 0, [1, 3, 6, 7, 8, 9], [0, 11, 2, 9, 5, 7]⟩,
  ⟨6, 0, 0, [2, 3, 6, 7, 8, 9], [0, 8, 2, 12, 7, 5]⟩,
  ⟨6, 0, 0, [0, 4, 6, 7, 8, 9], [0, 3, 9, 8, 7, 6]⟩
]

/-- Group `2` of `modelsShard3_c2`: entries `918` to `921` of `enumMode1Models` (`4` models). -/
def modelsShard3_c2_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 4, 6, 7, 8, 9], [0, 3, 9, 10, 6, 7]⟩,
  ⟨6, 0, 0, [0, 4, 6, 7, 8, 9], [0, 4, 6, 7, 8, 9]⟩,
  ⟨6, 0, 0, [1, 4, 6, 7, 8, 9], [0, 13, 2, 9, 5, 7]⟩,
  ⟨6, 0, 0, [2, 4, 6, 7, 8, 9], [0, 13, 2, 12, 7, 5]⟩
]

/-- Group `3` of `modelsShard3_c2`: entries `922` to `925` of `enumMode1Models` (`4` models). -/
def modelsShard3_c2_g3 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 6, 7, 8, 9], [0, 6, 8, 7, 5, 11]⟩,
  ⟨6, 0, 0, [3, 4, 6, 7, 8, 9], [0, 7, 9, 8, 3, 14]⟩,
  ⟨6, 0, 0, [3, 4, 6, 7, 8, 9], [0, 7, 10, 6, 1, 13]⟩,
  ⟨6, 0, 0, [2, 5, 6, 7, 8, 9], [0, 11, 2, 12, 7, 5]⟩
]

/-- Group `4` of `modelsShard3_c2`: entries `926` to `929` of `enumMode1Models` (`4` models). -/
def modelsShard3_c2_g4 : List ModelSpec := [
  ⟨6, 0, 0, [3, 5, 6, 7, 8, 9], [0, 11, 9, 10, 3, 12]⟩,
  ⟨6, 0, 0, [3, 5, 6, 7, 8, 9], [0, 14, 7, 6, 2, 15]⟩,
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 9], [0, 7, 13, 4, 10, 6]⟩,
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 9], [0, 7, 14, 5, 9, 8]⟩
]

/-- Group `5` of `modelsShard3_c2`: entries `930` to `933` of `enumMode1Models` (`4` models). -/
def modelsShard3_c2_g5 : List ModelSpec := [
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 9], [0, 8, 12, 3, 10, 9]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 7, 10], [0, 1, 2, 4, 7, 10]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 7, 10], [0, 1, 3, 4, 7, 10]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 7, 10], [0, 4, 1, 2, 9, 6]⟩
]

/-- Group `6` of `modelsShard3_c2`: entries `934` to `935` of `enumMode1Models` (`2` models). -/
def modelsShard3_c2_g6 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 4, 7, 10], [0, 6, 11, 13, 9, 12]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 7, 10], [0, 8, 12, 14, 6, 13]⟩
]

/-- Chunk `2` of `modelsShard3`: entries `910` to `935` of `enumMode1Models` (`26` models), in the `7` groups `modelsShard3_c2_g0 ++ … ++ modelsShard3_c2_g6`.
The theorem `certsShard3_c2_ok` in `Cert3/Part0.lean` checks it with `checkModelList`. -/
def modelsShard3_c2 : List ModelSpec :=
  modelsShard3_c2_g0 ++ modelsShard3_c2_g1 ++ modelsShard3_c2_g2 ++ modelsShard3_c2_g3 ++ modelsShard3_c2_g4 ++ modelsShard3_c2_g5 ++ modelsShard3_c2_g6

/-- Group `0` of `modelsShard3_c3`: entries `936` to `939` of `enumMode1Models` (`4` models). -/
def modelsShard3_c3_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 5, 7, 10], [0, 1, 3, 5, 7, 10]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 7, 10], [0, 6, 11, 8, 9, 12]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 7, 10], [0, 3, 4, 5, 7, 10]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 7, 10], [0, 11, 13, 8, 9, 12]⟩
]

/-- Group `1` of `modelsShard3_c3`: entries `940` to `943` of `enumMode1Models` (`4` models). -/
def modelsShard3_c3_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 6, 7, 10], [0, 1, 4, 6, 7, 10]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 7, 10], [0, 3, 5, 8, 7, 9]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 7, 10], [0, 6, 13, 2, 9, 12]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 7, 10], [0, 8, 11, 3, 10, 12]⟩
]

/-- Group `2` of `modelsShard3_c3`: entries `944` to `947` of `enumMode1Models` (`4` models). -/
def modelsShard3_c3_g2 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 4, 6, 7, 10], [0, 8, 14, 1, 6, 13]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 10], [0, 3, 4, 6, 7, 10]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 10], [0, 4, 3, 9, 8, 10]⟩,
  ⟨6, 0, 0, [1, 3, 4, 6, 7, 10], [0, 11, 13, 2, 9, 12]⟩
]

/-- Group `3` of `modelsShard3_c3`: entries `948` to `951` of `enumMode1Models` (`4` models). -/
def modelsShard3_c3_g3 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 4, 6, 7, 10], [0, 11, 14, 2, 6, 15]⟩,
  ⟨6, 0, 0, [2, 3, 4, 6, 7, 10], [0, 6, 11, 3, 12, 10]⟩,
  ⟨6, 0, 0, [2, 3, 4, 6, 7, 10], [0, 7, 14, 1, 13, 6]⟩,
  ⟨6, 0, 0, [2, 3, 4, 6, 7, 10], [0, 8, 13, 2, 12, 9]⟩
]

/-- Group `4` of `modelsShard3_c3`: entries `952` to `955` of `enumMode1Models` (`4` models). -/
def modelsShard3_c3_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 5, 6, 7, 10], [0, 3, 5, 6, 7, 10]⟩,
  ⟨6, 0, 0, [3, 4, 5, 6, 7, 10], [0, 7, 14, 10, 6, 4]⟩,
  ⟨6, 0, 0, [0, 1, 2, 7, 8, 10], [0, 1, 2, 7, 8, 10]⟩,
  ⟨6, 0, 0, [0, 1, 3, 7, 8, 10], [0, 1, 3, 7, 8, 10]⟩
]

/-- Group `5` of `modelsShard3_c3`: entries `956` to `957` of `enumMode1Models` (`2` models). -/
def modelsShard3_c3_g5 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 7, 8, 10], [0, 6, 11, 9, 5, 12]⟩,
  ⟨6, 0, 0, [1, 2, 3, 7, 8, 10], [0, 7, 14, 10, 3, 13]⟩
]

/-- Chunk `3` of `modelsShard3`: entries `936` to `957` of `enumMode1Models` (`22` models), in the `6` groups `modelsShard3_c3_g0 ++ … ++ modelsShard3_c3_g5`.
The theorem `certsShard3_c3_ok` in `Cert3/Part1.lean` checks it with `checkModelList`. -/
def modelsShard3_c3 : List ModelSpec :=
  modelsShard3_c3_g0 ++ modelsShard3_c3_g1 ++ modelsShard3_c3_g2 ++ modelsShard3_c3_g3 ++ modelsShard3_c3_g4 ++ modelsShard3_c3_g5

/-- Group `0` of `modelsShard3_c4`: entries `958` to `961` of `enumMode1Models` (`4` models). -/
def modelsShard3_c4_g0 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 7, 8, 10], [0, 8, 12, 6, 2, 13]⟩,
  ⟨6, 0, 0, [0, 1, 4, 7, 8, 10], [0, 1, 4, 7, 8, 10]⟩,
  ⟨6, 0, 0, [1, 2, 4, 7, 8, 10], [0, 6, 13, 9, 5, 12]⟩,
  ⟨6, 0, 0, [1, 3, 4, 7, 8, 10], [0, 11, 13, 9, 5, 12]⟩
]

/-- Group `1` of `modelsShard3_c4`: entries `962` to `965` of `enumMode1Models` (`4` models). -/
def modelsShard3_c4_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 5, 7, 8, 10], [0, 1, 5, 7, 8, 10]⟩,
  ⟨6, 0, 0, [0, 2, 5, 7, 8, 10], [0, 1, 3, 10, 9, 7]⟩,
  ⟨6, 0, 0, [1, 2, 5, 7, 8, 10], [0, 6, 8, 9, 5, 12]⟩,
  ⟨6, 0, 0, [1, 2, 5, 7, 8, 10], [0, 8, 6, 10, 4, 12]⟩
]

/-- Group `2` of `modelsShard3_c4`: entries `966` to `969` of `enumMode1Models` (`4` models). -/
def modelsShard3_c4_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 5, 7, 8, 10], [0, 3, 5, 7, 8, 10]⟩,
  ⟨6, 0, 0, [1, 3, 5, 7, 8, 10], [0, 11, 8, 9, 5, 12]⟩,
  ⟨6, 0, 0, [2, 3, 5, 7, 8, 10], [0, 8, 11, 12, 7, 9]⟩,
  ⟨6, 0, 0, [1, 4, 5, 7, 8, 10], [0, 13, 8, 9, 5, 12]⟩
]

/-- Group `3` of `modelsShard3_c4`: entries `970` to `973` of `enumMode1Models` (`4` models). -/
def modelsShard3_c4_g3 : List ModelSpec := [
  ⟨6, 0, 0, [2, 4, 5, 7, 8, 10], [0, 13, 11, 12, 7, 9]⟩,
  ⟨6, 0, 0, [0, 1, 6, 7, 8, 10], [0, 1, 6, 7, 8, 10]⟩,
  ⟨6, 0, 0, [1, 2, 6, 7, 8, 10], [0, 6, 1, 8, 3, 11]⟩,
  ⟨6, 0, 0, [1, 3, 6, 7, 8, 10], [0, 11, 2, 9, 5, 12]⟩
]

/-- Group `4` of `modelsShard3_c4`: entries `974` to `977` of `enumMode1Models` (`4` models). -/
def modelsShard3_c4_g4 : List ModelSpec := [
  ⟨6, 0, 0, [1, 4, 6, 7, 8, 10], [0, 13, 2, 9, 5, 12]⟩,
  ⟨6, 0, 0, [2, 4, 6, 7, 8, 10], [0, 13, 2, 12, 7, 9]⟩,
  ⟨6, 0, 0, [0, 5, 6, 7, 8, 10], [0, 3, 6, 10, 9, 7]⟩,
  ⟨6, 0, 0, [0, 5, 6, 7, 8, 10], [0, 3, 7, 8, 9, 6]⟩
]

/-- Group `5` of `modelsShard3_c4`: entries `978` to `981` of `enumMode1Models` (`4` models). -/
def modelsShard3_c4_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 5, 6, 7, 8, 10], [0, 4, 8, 7, 6, 9]⟩,
  ⟨6, 0, 0, [1, 5, 6, 7, 8, 10], [0, 8, 2, 9, 5, 12]⟩,
  ⟨6, 0, 0, [2, 5, 6, 7, 8, 10], [0, 11, 2, 12, 7, 9]⟩,
  ⟨6, 0, 0, [3, 5, 6, 7, 8, 10], [0, 14, 7, 6, 2, 4]⟩
]

/-- Group `6` of `modelsShard3_c4`: entries `982` to `983` of `enumMode1Models` (`2` models). -/
def modelsShard3_c4_g6 : List ModelSpec := [
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 10], [0, 7, 13, 4, 10, 1]⟩,
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 10], [0, 7, 14, 5, 9, 3]⟩
]

/-- Chunk `4` of `modelsShard3`: entries `958` to `983` of `enumMode1Models` (`26` models), in the `7` groups `modelsShard3_c4_g0 ++ … ++ modelsShard3_c4_g6`.
The theorem `certsShard3_c4_ok` in `Cert3/Part1.lean` checks it with `checkModelList`. -/
def modelsShard3_c4 : List ModelSpec :=
  modelsShard3_c4_g0 ++ modelsShard3_c4_g1 ++ modelsShard3_c4_g2 ++ modelsShard3_c4_g3 ++ modelsShard3_c4_g4 ++ modelsShard3_c4_g5 ++ modelsShard3_c4_g6

/-- Group `0` of `modelsShard3_c5`: entries `984` to `987` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g0 : List ModelSpec := [
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 10], [0, 8, 13, 1, 6, 4]⟩,
  ⟨6, 0, 0, [0, 1, 7, 8, 9, 10], [0, 1, 7, 8, 9, 10]⟩,
  ⟨6, 0, 0, [1, 2, 7, 8, 9, 10], [0, 6, 8, 3, 10, 11]⟩,
  ⟨6, 0, 0, [1, 2, 7, 8, 9, 10], [0, 8, 6, 2, 9, 13]⟩
]

/-- Group `1` of `modelsShard3_c5`: entries `988` to `991` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g1 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 7, 8, 9, 10], [0, 8, 10, 4, 7, 12]⟩,
  ⟨6, 0, 0, [1, 3, 7, 8, 9, 10], [0, 11, 6, 1, 8, 15]⟩,
  ⟨6, 0, 0, [1, 3, 7, 8, 9, 10], [0, 11, 9, 5, 7, 12]⟩,
  ⟨6, 0, 0, [1, 3, 7, 8, 9, 10], [0, 13, 8, 1, 6, 14]⟩
]

/-- Group `2` of `modelsShard3_c5`: entries `992` to `995` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g2 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 7, 8, 9, 10], [0, 6, 11, 10, 4, 7]⟩,
  ⟨6, 0, 0, [2, 3, 7, 8, 9, 10], [0, 8, 12, 7, 5, 9]⟩,
  ⟨6, 0, 0, [1, 4, 7, 8, 9, 10], [0, 13, 9, 5, 7, 12]⟩,
  ⟨6, 0, 0, [3, 5, 7, 8, 9, 10], [0, 14, 6, 1, 13, 4]⟩
]

/-- Group `3` of `modelsShard3_c5`: entries `996` to `999` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 6, 7, 8, 9, 10], [0, 6, 7, 8, 9, 10]⟩,
  ⟨6, 0, 0, [0, 6, 7, 8, 9, 10], [0, 7, 6, 10, 9, 8]⟩,
  ⟨6, 0, 0, [0, 6, 7, 8, 9, 10], [0, 7, 8, 9, 10, 6]⟩,
  ⟨6, 0, 0, [0, 6, 7, 8, 9, 10], [0, 8, 7, 6, 10, 9]⟩
]

/-- Group `4` of `modelsShard3_c5`: entries `1000` to `1003` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 6, 7, 8, 9, 10], [0, 8, 9, 10, 6, 7]⟩,
  ⟨6, 0, 0, [1, 6, 7, 8, 9, 10], [0, 1, 8, 3, 10, 11]⟩,
  ⟨6, 0, 0, [3, 6, 7, 8, 9, 10], [0, 6, 7, 4, 15, 2]⟩,
  ⟨6, 0, 0, [3, 6, 7, 8, 9, 10], [0, 7, 6, 2, 15, 4]⟩
]

/-- Group `5` of `modelsShard3_c5`: entries `1004` to `1007` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g5 : List ModelSpec := [
  ⟨6, 0, 0, [3, 6, 7, 8, 9, 10], [0, 8, 9, 5, 14, 3]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 9, 10], [0, 13, 1, 6, 10, 4]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 9, 10], [0, 13, 4, 10, 6, 1]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 9, 10], [0, 14, 3, 8, 9, 5]⟩
]

/-- Group `6` of `modelsShard3_c5`: entries `1008` to `1011` of `enumMode1Models` (`4` models). -/
def modelsShard3_c5_g6 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 3, 4, 11], [0, 1, 2, 3, 4, 11]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 5, 11], [0, 1, 3, 4, 5, 11]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 5, 11], [0, 6, 11, 13, 8, 3]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 11], [0, 1, 2, 4, 6, 11]⟩
]

/-- Group `7` of `modelsShard3_c5`: entries `1012` to `1013` of `enumMode1Models` (`2` models). -/
def modelsShard3_c5_g7 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 11], [0, 3, 4, 1, 10, 14]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 6, 11], [0, 4, 3, 1, 10, 15]⟩
]

/-- Chunk `5` of `modelsShard3`: entries `984` to `1013` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard3_c5_g0 ++ … ++ modelsShard3_c5_g7`.
The theorem `certsShard3_c5_ok` in `Cert3/Part1.lean` checks it with `checkModelList`. -/
def modelsShard3_c5 : List ModelSpec :=
  modelsShard3_c5_g0 ++ modelsShard3_c5_g1 ++ modelsShard3_c5_g2 ++ modelsShard3_c5_g3 ++ modelsShard3_c5_g4 ++ modelsShard3_c5_g5 ++ modelsShard3_c5_g6 ++ modelsShard3_c5_g7

/-- Group `0` of `modelsShard3_c6`: entries `1014` to `1017` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 6, 11], [0, 1, 3, 4, 6, 11]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 6, 11], [0, 6, 11, 13, 2, 3]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 6, 11], [0, 6, 13, 8, 2, 3]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 6, 11], [0, 11, 13, 8, 2, 3]⟩
]

/-- Group `1` of `modelsShard3_c6`: entries `1018` to `1021` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 4, 7, 11], [0, 1, 2, 4, 7, 11]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 7, 11], [0, 1, 3, 4, 7, 11]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 7, 11], [0, 1, 5, 4, 10, 12]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 7, 11], [0, 6, 11, 13, 9, 3]⟩
]

/-- Group `2` of `modelsShard3_c6`: entries `1022` to `1025` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 4, 5, 7, 11], [0, 1, 4, 3, 10, 12]⟩,
  ⟨6, 0, 0, [1, 2, 4, 5, 7, 11], [0, 6, 13, 8, 9, 3]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 7, 11], [0, 1, 5, 4, 7, 15]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 7, 11], [0, 3, 2, 1, 6, 13]⟩
]

/-- Group `3` of `modelsShard3_c6`: entries `1026` to `1029` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 7, 11], [0, 3, 4, 5, 7, 11]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 7, 11], [0, 11, 13, 8, 9, 3]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 7, 11], [0, 8, 13, 11, 12, 10]⟩,
  ⟨6, 0, 0, [0, 2, 4, 6, 7, 11], [0, 1, 4, 6, 10, 12]⟩
]

/-- Group `4` of `modelsShard3_c6`: entries `1030` to `1033` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g4 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 4, 6, 7, 11], [0, 6, 13, 2, 9, 3]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 11], [0, 3, 2, 7, 6, 13]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 11], [0, 3, 4, 6, 7, 11]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 7, 11], [0, 4, 3, 9, 8, 11]⟩
]

/-- Group `5` of `modelsShard3_c6`: entries `1034` to `1037` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g5 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 4, 6, 7, 11], [0, 11, 13, 2, 9, 3]⟩,
  ⟨6, 0, 0, [2, 3, 4, 6, 7, 11], [0, 8, 13, 2, 12, 10]⟩,
  ⟨6, 0, 0, [2, 4, 5, 6, 7, 11], [0, 13, 11, 2, 12, 10]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 8, 11], [0, 1, 3, 4, 8, 11]⟩
]

/-- Group `6` of `modelsShard3_c6`: entries `1038` to `1041` of `enumMode1Models` (`4` models). -/
def modelsShard3_c6_g6 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 3, 4, 8, 11], [0, 1, 5, 4, 9, 12]⟩,
  ⟨6, 0, 0, [0, 1, 3, 5, 8, 11], [0, 1, 3, 5, 8, 11]⟩,
  ⟨6, 0, 0, [0, 2, 3, 5, 8, 11], [0, 1, 5, 3, 9, 12]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 8, 11], [0, 6, 11, 8, 5, 3]⟩
]

/-- Chunk `6` of `modelsShard3`: entries `1014` to `1041` of `enumMode1Models` (`28` models), in the `7` groups `modelsShard3_c6_g0 ++ … ++ modelsShard3_c6_g6`.
The theorem `certsShard3_c6_ok` in `Cert3/Part2.lean` checks it with `checkModelList`. -/
def modelsShard3_c6 : List ModelSpec :=
  modelsShard3_c6_g0 ++ modelsShard3_c6_g1 ++ modelsShard3_c6_g2 ++ modelsShard3_c6_g3 ++ modelsShard3_c6_g4 ++ modelsShard3_c6_g5 ++ modelsShard3_c6_g6

/-- Group `0` of `modelsShard3_c7`: entries `1042` to `1045` of `enumMode1Models` (`4` models). -/
def modelsShard3_c7_g0 : List ModelSpec := [
  ⟨6, 0, 0, [1, 2, 3, 5, 8, 11], [0, 7, 13, 10, 1, 3]⟩,
  ⟨6, 0, 0, [1, 2, 3, 5, 8, 11], [0, 8, 13, 6, 4, 2]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 8, 11], [0, 1, 5, 4, 6, 15]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 8, 11], [0, 3, 2, 1, 10, 13]⟩
]

/-- Group `1` of `modelsShard3_c7`: entries `1046` to `1049` of `enumMode1Models` (`4` models). -/
def modelsShard3_c7_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 8, 11], [0, 3, 4, 5, 8, 11]⟩,
  ⟨6, 0, 0, [1, 3, 4, 5, 8, 11], [0, 11, 13, 8, 5, 3]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 8, 11], [0, 7, 13, 11, 8, 10]⟩,
  ⟨6, 0, 0, [2, 3, 4, 5, 8, 11], [0, 8, 13, 11, 7, 10]⟩
]

/-- Group `2` of `modelsShard3_c7`: entries `1050` to `1053` of `enumMode1Models` (`4` models). -/
def modelsShard3_c7_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 6, 8, 11], [0, 1, 4, 6, 8, 11]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 8, 11], [0, 3, 5, 8, 10, 12]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 8, 11], [0, 4, 1, 10, 7, 15]⟩,
  ⟨6, 0, 0, [0, 2, 4, 6, 8, 11], [0, 1, 4, 6, 9, 12]⟩
]

/-- Group `3` of `modelsShard3_c7`: entries `1054` to `1057` of `enumMode1Models` (`4` models). -/
def modelsShard3_c7_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 4, 6, 8, 11], [0, 3, 1, 10, 7, 15]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 8, 11], [0, 6, 13, 2, 5, 3]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 8, 11], [0, 7, 15, 5, 3, 1]⟩,
  ⟨6, 0, 0, [1, 2, 4, 6, 8, 11], [0, 8, 14, 1, 4, 2]⟩
]

/-- Group `4` of `modelsShard3_c7`: entries `1058` to `1061` of `enumMode1Models` (`4` models). -/
def modelsShard3_c7_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 6, 8, 11], [0, 3, 2, 7, 10, 13]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 8, 11], [0, 3, 4, 6, 8, 11]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 8, 11], [0, 4, 3, 9, 7, 11]⟩,
  ⟨6, 0, 0, [1, 3, 4, 6, 8, 11], [0, 11, 13, 2, 5, 3]⟩
]

/-- Group `5` of `modelsShard3_c7`: entries `1062` to `1064` of `enumMode1Models` (`3` models). -/
def modelsShard3_c7_g5 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 4, 6, 8, 11], [0, 8, 13, 2, 7, 10]⟩,
  ⟨6, 0, 0, [2, 3, 5, 6, 8, 11], [0, 8, 11, 2, 7, 10]⟩,
  ⟨6, 0, 0, [0, 4, 5, 6, 8, 11], [0, 1, 2, 10, 7, 15]⟩
]

/-- Chunk `7` of `modelsShard3`: entries `1042` to `1064` of `enumMode1Models` (`23` models), in the `6` groups `modelsShard3_c7_g0 ++ … ++ modelsShard3_c7_g5`.
The theorem `certsShard3_c7_ok` in `Cert3/Part2.lean` checks it with `checkModelList`. -/
def modelsShard3_c7 : List ModelSpec :=
  modelsShard3_c7_g0 ++ modelsShard3_c7_g1 ++ modelsShard3_c7_g2 ++ modelsShard3_c7_g3 ++ modelsShard3_c7_g4 ++ modelsShard3_c7_g5

/-- Group `0` of `modelsShard3_c8`: entries `1065` to `1068` of `enumMode1Models` (`4` models). -/
def modelsShard3_c8_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 4, 5, 6, 8, 11], [0, 4, 3, 6, 9, 12]⟩,
  ⟨6, 0, 0, [1, 4, 5, 6, 8, 11], [0, 13, 8, 2, 5, 3]⟩,
  ⟨6, 0, 0, [2, 4, 5, 6, 8, 11], [0, 13, 11, 2, 7, 10]⟩,
  ⟨6, 0, 0, [3, 4, 5, 6, 8, 11], [0, 7, 14, 10, 1, 15]⟩
]

/-- Group `1` of `modelsShard3_c8`: entries `1069` to `1072` of `enumMode1Models` (`4` models). -/
def modelsShard3_c8_g1 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 6, 8, 11], [0, 8, 12, 6, 4, 11]⟩,
  ⟨6, 0, 0, [0, 1, 3, 7, 8, 11], [0, 1, 3, 7, 8, 11]⟩,
  ⟨6, 0, 0, [0, 1, 4, 7, 8, 11], [0, 1, 4, 7, 8, 11]⟩,
  ⟨6, 0, 0, [0, 2, 4, 7, 8, 11], [0, 1, 4, 10, 9, 12]⟩
]

/-- Group `2` of `modelsShard3_c8`: entries `1073` to `1076` of `enumMode1Models` (`4` models). -/
def modelsShard3_c8_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 7, 8, 11], [0, 1, 2, 9, 8, 14]⟩,
  ⟨6, 0, 0, [0, 3, 4, 7, 8, 11], [0, 1, 5, 7, 6, 15]⟩,
  ⟨6, 0, 0, [0, 3, 4, 7, 8, 11], [0, 3, 2, 6, 10, 13]⟩,
  ⟨6, 0, 0, [0, 3, 4, 7, 8, 11], [0, 3, 4, 7, 8, 11]⟩
]

/-- Group `3` of `modelsShard3_c8`: entries `1077` to `1080` of `enumMode1Models` (`4` models). -/
def modelsShard3_c8_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 7, 8, 11], [0, 4, 3, 8, 7, 11]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 8, 11], [0, 1, 4, 7, 6, 15]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 8, 11], [0, 3, 1, 6, 10, 13]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 8, 11], [0, 3, 5, 7, 8, 11]⟩
]

/-- Group `4` of `modelsShard3_c8`: entries `1081` to `1083` of `enumMode1Models` (`3` models). -/
def modelsShard3_c8_g4 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 5, 7, 8, 11], [0, 11, 8, 9, 5, 3]⟩,
  ⟨6, 0, 0, [1, 3, 5, 7, 8, 11], [0, 13, 6, 7, 4, 2]⟩,
  ⟨6, 0, 0, [2, 3, 5, 7, 8, 11], [0, 8, 11, 12, 7, 10]⟩
]

/-- Chunk `8` of `modelsShard3`: entries `1065` to `1083` of `enumMode1Models` (`19` models), in the `5` groups `modelsShard3_c8_g0 ++ … ++ modelsShard3_c8_g4`.
The theorem `certsShard3_c8_ok` in `Cert3/Part2.lean` checks it with `checkModelList`. -/
def modelsShard3_c8 : List ModelSpec :=
  modelsShard3_c8_g0 ++ modelsShard3_c8_g1 ++ modelsShard3_c8_g2 ++ modelsShard3_c8_g3 ++ modelsShard3_c8_g4

/-- Group `0` of `modelsShard3_c9`: entries `1084` to `1087` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g0 : List ModelSpec := [
  ⟨6, 0, 0, [2, 3, 5, 7, 8, 11], [0, 8, 14, 13, 9, 6]⟩,
  ⟨6, 0, 0, [0, 4, 5, 7, 8, 11], [0, 1, 2, 6, 7, 15]⟩,
  ⟨6, 0, 0, [0, 4, 5, 7, 8, 11], [0, 3, 4, 10, 6, 13]⟩,
  ⟨6, 0, 0, [0, 4, 5, 7, 8, 11], [0, 4, 3, 10, 9, 12]⟩
]

/-- Group `1` of `modelsShard3_c9`: entries `1088` to `1091` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g1 : List ModelSpec := [
  ⟨6, 0, 0, [2, 4, 5, 7, 8, 11], [0, 13, 11, 12, 7, 10]⟩,
  ⟨6, 0, 0, [3, 4, 5, 7, 8, 11], [0, 7, 14, 6, 1, 15]⟩,
  ⟨6, 0, 0, [3, 4, 5, 7, 8, 11], [0, 8, 12, 7, 4, 11]⟩,
  ⟨6, 0, 0, [3, 4, 5, 7, 8, 11], [0, 8, 13, 9, 2, 14]⟩
]

/-- Group `2` of `modelsShard3_c9`: entries `1092` to `1095` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 6, 7, 8, 11], [0, 3, 6, 7, 8, 11]⟩,
  ⟨6, 0, 0, [0, 3, 6, 7, 8, 11], [0, 3, 7, 6, 10, 13]⟩,
  ⟨6, 0, 0, [0, 3, 6, 7, 8, 11], [0, 4, 8, 9, 10, 12]⟩,
  ⟨6, 0, 0, [0, 4, 6, 7, 8, 11], [0, 1, 10, 6, 7, 15]⟩
]

/-- Group `3` of `modelsShard3_c9`: entries `1096` to `1099` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 4, 6, 7, 8, 11], [0, 3, 9, 8, 7, 11]⟩,
  ⟨6, 0, 0, [0, 4, 6, 7, 8, 11], [0, 4, 6, 7, 8, 11]⟩,
  ⟨6, 0, 0, [1, 4, 6, 7, 8, 11], [0, 13, 2, 9, 5, 3]⟩,
  ⟨6, 0, 0, [3, 5, 6, 7, 8, 11], [0, 11, 6, 10, 4, 12]⟩
]

/-- Group `4` of `modelsShard3_c9`: entries `1100` to `1103` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g4 : List ModelSpec := [
  ⟨6, 0, 0, [3, 5, 6, 7, 8, 11], [0, 14, 7, 6, 2, 13]⟩,
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 11], [0, 6, 11, 1, 8, 14]⟩,
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 11], [0, 7, 14, 5, 9, 12]⟩,
  ⟨6, 0, 0, [4, 5, 6, 7, 8, 11], [0, 8, 13, 1, 6, 15]⟩
]

/-- Group `5` of `modelsShard3_c9`: entries `1104` to `1107` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 9, 11], [0, 1, 3, 4, 9, 11]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 9, 11], [0, 6, 11, 13, 7, 3]⟩,
  ⟨6, 0, 0, [1, 2, 3, 4, 9, 11], [0, 7, 13, 11, 6, 3]⟩,
  ⟨6, 0, 0, [0, 1, 3, 7, 9, 11], [0, 1, 3, 7, 9, 11]⟩
]

/-- Group `6` of `modelsShard3_c9`: entries `1108` to `1111` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g6 : List ModelSpec := [
  ⟨6, 0, 0, [0, 2, 3, 7, 9, 11], [0, 1, 5, 10, 8, 12]⟩,
  ⟨6, 0, 0, [1, 2, 3, 7, 9, 11], [0, 6, 11, 9, 7, 3]⟩,
  ⟨6, 0, 0, [1, 2, 3, 7, 9, 11], [0, 8, 12, 6, 9, 4]⟩,
  ⟨6, 0, 0, [1, 2, 4, 7, 9, 11], [0, 6, 13, 9, 7, 3]⟩
]

/-- Group `7` of `modelsShard3_c9`: entries `1112` to `1115` of `enumMode1Models` (`4` models). -/
def modelsShard3_c9_g7 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 7, 9, 11], [0, 1, 5, 7, 10, 15]⟩,
  ⟨6, 0, 0, [0, 3, 4, 7, 9, 11], [0, 3, 4, 7, 9, 11]⟩,
  ⟨6, 0, 0, [0, 3, 4, 7, 9, 11], [0, 4, 3, 8, 6, 11]⟩,
  ⟨6, 0, 0, [1, 3, 4, 7, 9, 11], [0, 11, 13, 9, 7, 3]⟩
]

/-- Chunk `9` of `modelsShard3`: entries `1084` to `1115` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c9_g0 ++ … ++ modelsShard3_c9_g7`.
The theorem `certsShard3_c9_ok` in `Cert3/Part3.lean` checks it with `checkModelList`. -/
def modelsShard3_c9 : List ModelSpec :=
  modelsShard3_c9_g0 ++ modelsShard3_c9_g1 ++ modelsShard3_c9_g2 ++ modelsShard3_c9_g3 ++ modelsShard3_c9_g4 ++ modelsShard3_c9_g5 ++ modelsShard3_c9_g6 ++ modelsShard3_c9_g7

/-- Group `0` of `modelsShard3_c10`: entries `1116` to `1119` of `enumMode1Models` (`4` models). -/
def modelsShard3_c10_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 5, 7, 9, 11], [0, 1, 4, 7, 10, 15]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 9, 11], [0, 3, 5, 7, 9, 11]⟩,
  ⟨6, 0, 0, [0, 3, 5, 7, 9, 11], [0, 4, 1, 8, 6, 11]⟩,
  ⟨6, 0, 0, [1, 3, 5, 7, 9, 11], [0, 11, 7, 6, 8, 4]⟩
]

/-- Group `1` of `modelsShard3_c10`: entries `1120` to `1123` of `enumMode1Models` (`4` models). -/
def modelsShard3_c10_g1 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 5, 7, 9, 11], [0, 11, 8, 9, 7, 3]⟩,
  ⟨6, 0, 0, [1, 3, 5, 7, 9, 11], [0, 13, 6, 7, 10, 2]⟩,
  ⟨6, 0, 0, [2, 3, 5, 7, 9, 11], [0, 6, 13, 12, 4, 9]⟩,
  ⟨6, 0, 0, [2, 3, 5, 7, 9, 11], [0, 8, 11, 12, 5, 10]⟩
]

/-- Group `2` of `modelsShard3_c10`: entries `1124` to `1127` of `enumMode1Models` (`4` models). -/
def modelsShard3_c10_g2 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 7, 9, 11], [0, 7, 14, 6, 13, 15]⟩,
  ⟨6, 0, 0, [3, 4, 5, 7, 9, 11], [0, 8, 13, 9, 12, 14]⟩,
  ⟨6, 0, 0, [2, 4, 6, 7, 9, 11], [0, 13, 2, 12, 5, 10]⟩,
  ⟨6, 0, 0, [3, 4, 6, 7, 9, 11], [0, 7, 9, 8, 14, 11]⟩
]

/-- Group `3` of `modelsShard3_c10`: entries `1128` to `1131` of `enumMode1Models` (`4` models). -/
def modelsShard3_c10_g3 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 6, 7, 9, 11], [0, 7, 10, 6, 13, 15]⟩,
  ⟨6, 0, 0, [3, 4, 6, 7, 9, 11], [0, 8, 10, 9, 12, 14]⟩,
  ⟨6, 0, 0, [0, 3, 4, 8, 9, 11], [0, 1, 5, 6, 10, 15]⟩,
  ⟨6, 0, 0, [0, 3, 4, 8, 9, 11], [0, 3, 4, 8, 9, 11]⟩
]

/-- Group `4` of `modelsShard3_c10`: entries `1132` to `1135` of `enumMode1Models` (`4` models). -/
def modelsShard3_c10_g4 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 8, 9, 11], [0, 4, 3, 7, 6, 11]⟩,
  ⟨6, 0, 0, [1, 3, 4, 8, 9, 11], [0, 11, 13, 5, 7, 3]⟩,
  ⟨6, 0, 0, [3, 4, 5, 8, 9, 11], [0, 7, 14, 1, 13, 15]⟩,
  ⟨6, 0, 0, [3, 4, 5, 8, 9, 11], [0, 8, 12, 4, 13, 11]⟩
]

/-- Group `5` of `modelsShard3_c10`: entries `1136` to `1139` of `enumMode1Models` (`4` models). -/
def modelsShard3_c10_g5 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 5, 8, 9, 11], [0, 8, 13, 2, 12, 14]⟩,
  ⟨6, 0, 0, [0, 4, 6, 8, 9, 11], [0, 3, 9, 7, 6, 11]⟩,
  ⟨6, 0, 0, [0, 4, 6, 8, 9, 11], [0, 4, 6, 8, 9, 11]⟩,
  ⟨6, 0, 0, [1, 4, 6, 8, 9, 11], [0, 13, 2, 5, 7, 3]⟩
]

/-- Group `6` of `modelsShard3_c10`: entry `1140` of `enumMode1Models` (`1` model). -/
def modelsShard3_c10_g6 : List ModelSpec := [
  ⟨6, 0, 0, [1, 4, 6, 8, 9, 11], [0, 14, 1, 4, 10, 2]⟩
]

/-- Chunk `10` of `modelsShard3`: entries `1116` to `1140` of `enumMode1Models` (`25` models), in the `7` groups `modelsShard3_c10_g0 ++ … ++ modelsShard3_c10_g6`.
The theorem `certsShard3_c10_ok` in `Cert3/Part3.lean` checks it with `checkModelList`. -/
def modelsShard3_c10 : List ModelSpec :=
  modelsShard3_c10_g0 ++ modelsShard3_c10_g1 ++ modelsShard3_c10_g2 ++ modelsShard3_c10_g3 ++ modelsShard3_c10_g4 ++ modelsShard3_c10_g5 ++ modelsShard3_c10_g6

/-- Group `0` of `modelsShard3_c11`: entries `1141` to `1144` of `enumMode1Models` (`4` models). -/
def modelsShard3_c11_g0 : List ModelSpec := [
  ⟨6, 0, 0, [3, 4, 6, 8, 9, 11], [0, 7, 9, 3, 14, 11]⟩,
  ⟨6, 0, 0, [3, 4, 6, 8, 9, 11], [0, 7, 10, 1, 13, 15]⟩,
  ⟨6, 0, 0, [3, 4, 6, 8, 9, 11], [0, 8, 6, 4, 13, 11]⟩,
  ⟨6, 0, 0, [3, 5, 7, 8, 9, 11], [0, 13, 9, 2, 12, 14]⟩
]

/-- Group `1` of `modelsShard3_c11`: entries `1145` to `1148` of `enumMode1Models` (`4` models). -/
def modelsShard3_c11_g1 : List ModelSpec := [
  ⟨6, 0, 0, [3, 5, 7, 8, 9, 11], [0, 14, 6, 1, 13, 15]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 9, 11], [0, 13, 1, 6, 10, 15]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 9, 11], [0, 14, 3, 8, 9, 11]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 10, 11], [0, 1, 3, 4, 10, 11]⟩
]

/-- Group `2` of `modelsShard3_c11`: entries `1149` to `1152` of `enumMode1Models` (`4` models). -/
def modelsShard3_c11_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 3, 4, 10, 11], [0, 1, 4, 3, 10, 11]⟩,
  ⟨6, 0, 0, [1, 3, 4, 7, 10, 11], [0, 11, 13, 9, 12, 3]⟩,
  ⟨6, 0, 0, [2, 4, 6, 7, 10, 11], [0, 13, 2, 12, 9, 10]⟩,
  ⟨6, 0, 0, [1, 3, 4, 8, 10, 11], [0, 11, 13, 5, 12, 3]⟩
]

/-- Group `3` of `modelsShard3_c11`: entries `1153` to `1156` of `enumMode1Models` (`4` models). -/
def modelsShard3_c11_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 5, 8, 10, 11], [0, 1, 4, 6, 8, 15]⟩,
  ⟨6, 0, 0, [0, 3, 5, 8, 10, 11], [0, 3, 5, 8, 10, 11]⟩,
  ⟨6, 0, 0, [1, 3, 5, 8, 10, 11], [0, 11, 8, 5, 12, 3]⟩,
  ⟨6, 0, 0, [1, 3, 5, 8, 10, 11], [0, 13, 6, 4, 12, 2]⟩
]

/-- Group `4` of `modelsShard3_c11`: entries `1157` to `1160` of `enumMode1Models` (`4` models). -/
def modelsShard3_c11_g4 : List ModelSpec := [
  ⟨6, 0, 0, [1, 3, 5, 8, 10, 11], [0, 13, 10, 1, 14, 3]⟩,
  ⟨6, 0, 0, [1, 4, 6, 8, 10, 11], [0, 13, 2, 5, 12, 3]⟩,
  ⟨6, 0, 0, [1, 4, 6, 8, 10, 11], [0, 13, 3, 5, 12, 2]⟩,
  ⟨6, 0, 0, [1, 4, 7, 8, 10, 11], [0, 13, 9, 5, 12, 3]⟩
]

/-- Group `5` of `modelsShard3_c11`: entries `1161` to `1164` of `enumMode1Models` (`4` models). -/
def modelsShard3_c11_g5 : List ModelSpec := [
  ⟨6, 0, 0, [3, 5, 7, 8, 10, 11], [0, 14, 6, 1, 4, 15]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 10, 11], [0, 13, 1, 6, 4, 15]⟩,
  ⟨6, 0, 0, [4, 6, 7, 8, 10, 11], [0, 14, 3, 8, 5, 11]⟩,
  ⟨6, 0, 0, [3, 5, 7, 9, 10, 11], [0, 14, 6, 13, 4, 15]⟩
]

/-- Group `6` of `modelsShard3_c11`: entries `1165` to `1167` of `enumMode1Models` (`3` models). -/
def modelsShard3_c11_g6 : List ModelSpec := [
  ⟨6, 0, 0, [3, 5, 8, 9, 10, 11], [0, 11, 4, 15, 2, 12]⟩,
  ⟨6, 0, 0, [3, 5, 8, 9, 10, 11], [0, 14, 1, 13, 4, 15]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 11, 12], [0, 1, 2, 4, 11, 12]⟩
]

/-- Chunk `11` of `modelsShard3`: entries `1141` to `1167` of `enumMode1Models` (`27` models), in the `7` groups `modelsShard3_c11_g0 ++ … ++ modelsShard3_c11_g6`.
The theorem `certsShard3_c11_ok` in `Cert3/Part4.lean` checks it with `checkModelList`. -/
def modelsShard3_c11 : List ModelSpec :=
  modelsShard3_c11_g0 ++ modelsShard3_c11_g1 ++ modelsShard3_c11_g2 ++ modelsShard3_c11_g3 ++ modelsShard3_c11_g4 ++ modelsShard3_c11_g5 ++ modelsShard3_c11_g6

/-- Group `0` of `modelsShard3_c12`: entries `1168` to `1171` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g0 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 2, 4, 11, 12], [0, 3, 4, 1, 14, 15]⟩,
  ⟨6, 0, 0, [0, 1, 2, 4, 11, 12], [0, 4, 3, 1, 15, 14]⟩,
  ⟨6, 0, 0, [0, 1, 3, 4, 11, 12], [0, 1, 3, 4, 11, 12]⟩,
  ⟨6, 0, 0, [0, 2, 3, 4, 11, 12], [0, 1, 5, 4, 12, 11]⟩
]

/-- Group `1` of `modelsShard3_c12`: entries `1172` to `1175` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g1 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 5, 11, 12], [0, 1, 2, 3, 14, 13]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 11, 12], [0, 3, 2, 1, 13, 14]⟩,
  ⟨6, 0, 0, [0, 3, 4, 5, 11, 12], [0, 3, 4, 5, 11, 12]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 11, 12], [0, 1, 4, 6, 11, 12]⟩
]

/-- Group `2` of `modelsShard3_c12`: entries `1176` to `1179` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g2 : List ModelSpec := [
  ⟨6, 0, 0, [0, 1, 4, 6, 11, 12], [0, 3, 1, 10, 14, 15]⟩,
  ⟨6, 0, 0, [0, 1, 4, 6, 11, 12], [0, 4, 1, 10, 15, 14]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 11, 12], [0, 1, 2, 7, 14, 13]⟩,
  ⟨6, 0, 0, [0, 3, 4, 6, 11, 12], [0, 3, 2, 7, 13, 14]⟩
]

/-- Group `3` of `modelsShard3_c12`: entries `1180` to `1183` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g3 : List ModelSpec := [
  ⟨6, 0, 0, [0, 3, 4, 6, 11, 12], [0, 3, 4, 6, 11, 12]⟩,
  ⟨6, 0, 0, [0, 1, 4, 7, 11, 12], [0, 1, 4, 7, 11, 12]⟩,
  ⟨6, 0, 0, [0, 4, 5, 7, 11, 12], [0, 1, 2, 6, 15, 14]⟩,
  ⟨6, 0, 0, [0, 4, 5, 7, 11, 12], [0, 4, 3, 10, 12, 11]⟩
]

/-- Group `4` of `modelsShard3_c12`: entries `1184` to `1187` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g4 : List ModelSpec := [
  ⟨6, 0, 0, [2, 4, 5, 7, 11, 12], [0, 13, 11, 12, 10, 3]⟩,
  ⟨6, 0, 0, [0, 4, 6, 7, 11, 12], [0, 1, 10, 6, 15, 14]⟩,
  ⟨6, 0, 0, [0, 4, 6, 7, 11, 12], [0, 4, 6, 7, 11, 12]⟩,
  ⟨6, 0, 0, [0, 4, 5, 8, 11, 12], [0, 1, 2, 7, 15, 14]⟩
]

/-- Group `5` of `modelsShard3_c12`: entries `1188` to `1191` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g5 : List ModelSpec := [
  ⟨6, 0, 0, [0, 4, 5, 8, 11, 12], [0, 4, 3, 9, 12, 11]⟩,
  ⟨6, 0, 0, [0, 4, 6, 8, 11, 12], [0, 1, 10, 7, 15, 14]⟩,
  ⟨6, 0, 0, [0, 4, 6, 8, 11, 12], [0, 4, 6, 8, 11, 12]⟩,
  ⟨6, 0, 0, [0, 4, 8, 9, 11, 12], [0, 4, 8, 9, 11, 12]⟩
]

/-- Group `6` of `modelsShard3_c12`: entries `1192` to `1195` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g6 : List ModelSpec := [
  ⟨6, 0, 0, [4, 6, 8, 9, 11, 12], [0, 14, 8, 9, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 6], [0, 3, 4, 5, 1, 2, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 6], [0, 4, 3, 2, 1, 5, 10]⟩
]

/-- Group `7` of `modelsShard3_c12`: entries `1196` to `1199` of `enumMode1Models` (`4` models). -/
def modelsShard3_c12_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 7], [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 7], [0, 3, 2, 1, 5, 4, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 7], [0, 3, 4, 5, 1, 2, 6]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 6, 7], [0, 1, 2, 3, 4, 6, 7]⟩
]

/-- Chunk `12` of `modelsShard3`: entries `1168` to `1199` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c12_g0 ++ … ++ modelsShard3_c12_g7`.
The theorem `certsShard3_c12_ok` in `Cert3/Part4.lean` checks it with `checkModelList`. -/
def modelsShard3_c12 : List ModelSpec :=
  modelsShard3_c12_g0 ++ modelsShard3_c12_g1 ++ modelsShard3_c12_g2 ++ modelsShard3_c12_g3 ++ modelsShard3_c12_g4 ++ modelsShard3_c12_g5 ++ modelsShard3_c12_g6 ++ modelsShard3_c12_g7

/-- Group `0` of `modelsShard3_c13`: entries `1200` to `1203` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g0 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 6, 7], [0, 3, 4, 5, 1, 10, 6]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 6, 7], [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 6, 7], [0, 3, 4, 5, 2, 10, 6]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 6, 7], [0, 1, 2, 4, 5, 6, 7]⟩
]

/-- Group `1` of `modelsShard3_c13`: entries `1204` to `1207` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 6, 7], [0, 3, 4, 1, 2, 10, 6]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 6, 7], [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 6, 7], [0, 3, 5, 1, 2, 10, 6]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 6, 7], [0, 1, 5, 4, 3, 6, 10]⟩
]

/-- Group `2` of `modelsShard3_c13`: entries `1208` to `1211` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 6, 7], [0, 4, 3, 2, 1, 7, 6]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 6, 7], [0, 6, 11, 13, 8, 2, 9]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 6, 7], [0, 7, 14, 11, 9, 4, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 8], [0, 1, 2, 3, 4, 5, 8]⟩
]

/-- Group `3` of `modelsShard3_c13`: entries `1212` to `1215` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 6, 8], [0, 1, 2, 3, 4, 6, 8]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 6, 8], [0, 1, 2, 3, 5, 6, 8]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 6, 8], [0, 1, 2, 4, 5, 6, 8]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 6, 8], [0, 1, 3, 4, 5, 6, 8]⟩
]

/-- Group `4` of `modelsShard3_c13`: entries `1216` to `1219` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 6, 8], [0, 1, 5, 4, 3, 6, 9]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 6, 8], [0, 6, 11, 13, 8, 2, 5]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 7, 8], [0, 1, 2, 3, 5, 7, 8]⟩
]

/-- Group `5` of `modelsShard3_c13`: entries `1220` to `1223` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g5 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 7, 8], [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 7, 8], [0, 1, 3, 4, 5, 7, 8]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 7, 8], [0, 1, 5, 4, 3, 10, 9]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 7, 8], [0, 6, 11, 13, 8, 9, 5]⟩
]

/-- Group `6` of `modelsShard3_c13`: entries `1224` to `1227` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 6, 7, 8], [0, 1, 2, 3, 6, 7, 8]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 7, 8], [0, 1, 2, 4, 6, 7, 8]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 7, 8], [0, 1, 3, 4, 6, 7, 8]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 7, 8], [0, 1, 5, 4, 6, 10, 9]⟩
]

/-- Group `7` of `modelsShard3_c13`: entries `1228` to `1231` of `enumMode1Models` (`4` models). -/
def modelsShard3_c13_g7 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 7, 8], [0, 6, 11, 13, 2, 9, 5]⟩,
  ⟨7, 0, 0, [0, 1, 2, 5, 6, 7, 8], [0, 1, 2, 5, 6, 7, 8]⟩,
  ⟨7, 0, 0, [0, 2, 3, 5, 6, 7, 8], [0, 1, 5, 3, 6, 10, 9]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 6, 7, 8], [0, 6, 11, 8, 2, 9, 5]⟩
]

/-- Chunk `13` of `modelsShard3`: entries `1200` to `1231` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c13_g0 ++ … ++ modelsShard3_c13_g7`.
The theorem `certsShard3_c13_ok` in `Cert3/Part5.lean` checks it with `checkModelList`. -/
def modelsShard3_c13 : List ModelSpec :=
  modelsShard3_c13_g0 ++ modelsShard3_c13_g1 ++ modelsShard3_c13_g2 ++ modelsShard3_c13_g3 ++ modelsShard3_c13_g4 ++ modelsShard3_c13_g5 ++ modelsShard3_c13_g6 ++ modelsShard3_c13_g7

/-- Group `0` of `modelsShard3_c14`: entries `1232` to `1235` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g0 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 5, 6, 7, 8], [0, 1, 4, 3, 6, 10, 9]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 6, 7, 8], [0, 6, 13, 8, 2, 9, 5]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 6, 7, 8], [0, 8, 13, 11, 2, 12, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 7, 9], [0, 1, 2, 3, 4, 7, 9]⟩
]

/-- Group `1` of `modelsShard3_c14`: entries `1236` to `1239` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 7, 9], [0, 1, 2, 3, 5, 7, 9]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 7, 9], [0, 1, 2, 4, 5, 7, 9]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 7, 9], [0, 1, 3, 4, 5, 7, 9]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 7, 9], [0, 1, 5, 4, 3, 10, 8]⟩
]

/-- Group `2` of `modelsShard3_c14`: entries `1240` to `1243` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g2 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 7, 9], [0, 6, 11, 13, 8, 9, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 6, 7, 9], [0, 1, 2, 3, 6, 7, 9]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 7, 9], [0, 1, 2, 4, 6, 7, 9]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 7, 9], [0, 1, 3, 4, 6, 7, 9]⟩
]

/-- Group `3` of `modelsShard3_c14`: entries `1244` to `1247` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 7, 9], [0, 1, 5, 4, 6, 10, 8]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 7, 9], [0, 6, 11, 13, 2, 9, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 5, 6, 7, 9], [0, 1, 2, 5, 6, 7, 9]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 6, 7, 9], [0, 1, 3, 5, 6, 7, 9]⟩
]

/-- Group `4` of `modelsShard3_c14`: entries `1248` to `1251` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 5, 6, 7, 9], [0, 1, 5, 3, 6, 10, 8]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 6, 7, 9], [0, 6, 11, 8, 2, 9, 7]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 6, 7, 9], [0, 1, 4, 5, 6, 7, 9]⟩,
  ⟨7, 0, 0, [0, 2, 4, 5, 6, 7, 9], [0, 1, 4, 3, 6, 10, 8]⟩
]

/-- Group `5` of `modelsShard3_c14`: entries `1252` to `1255` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g5 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 4, 5, 6, 7, 9], [0, 6, 13, 8, 2, 9, 7]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 7, 9], [0, 3, 4, 5, 6, 7, 9]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 6, 7, 9], [0, 11, 13, 8, 2, 9, 7]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 6, 7, 9], [0, 8, 13, 11, 2, 12, 5]⟩
]

/-- Group `6` of `modelsShard3_c14`: entries `1256` to `1259` of `enumMode1Models` (`4` models). -/
def modelsShard3_c14_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 8, 9]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 8, 9], [0, 1, 2, 3, 5, 8, 9]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 8, 9], [0, 1, 3, 4, 5, 8, 9]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 8, 9], [0, 6, 11, 13, 8, 5, 7]⟩
]

/-- Group `7` of `modelsShard3_c14`: entry `1260` of `enumMode1Models` (`1` model). -/
def modelsShard3_c14_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 8, 9], [0, 1, 2, 4, 6, 8, 9]⟩
]

/-- Chunk `14` of `modelsShard3`: entries `1232` to `1260` of `enumMode1Models` (`29` models), in the `8` groups `modelsShard3_c14_g0 ++ … ++ modelsShard3_c14_g7`.
The theorem `certsShard3_c14_ok` in `Cert3/Part5.lean` checks it with `checkModelList`. -/
def modelsShard3_c14 : List ModelSpec :=
  modelsShard3_c14_g0 ++ modelsShard3_c14_g1 ++ modelsShard3_c14_g2 ++ modelsShard3_c14_g3 ++ modelsShard3_c14_g4 ++ modelsShard3_c14_g5 ++ modelsShard3_c14_g6 ++ modelsShard3_c14_g7

/-- Group `0` of `modelsShard3_c15`: entries `1261` to `1264` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g0 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 8, 9], [0, 1, 3, 4, 6, 8, 9]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 8, 9], [0, 1, 5, 4, 6, 9, 8]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 8, 9], [0, 6, 11, 13, 2, 5, 7]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 6, 8, 9], [0, 1, 3, 5, 6, 8, 9]⟩
]

/-- Group `1` of `modelsShard3_c15`: entries `1265` to `1268` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g1 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 5, 6, 8, 9], [0, 6, 11, 8, 2, 5, 7]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 8, 9], [0, 3, 4, 5, 6, 8, 9]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 6, 8, 9], [0, 11, 13, 8, 2, 5, 7]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 7, 8, 9], [0, 1, 2, 4, 7, 8, 9]⟩
]

/-- Group `2` of `modelsShard3_c15`: entries `1269` to `1272` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 5, 7, 8, 9], [0, 1, 2, 5, 7, 8, 9]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 7, 8, 9], [0, 1, 3, 5, 7, 8, 9]⟩,
  ⟨7, 0, 0, [0, 2, 3, 5, 7, 8, 9], [0, 1, 5, 3, 10, 9, 8]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 7, 8, 9], [0, 6, 11, 8, 9, 5, 7]⟩
]

/-- Group `3` of `modelsShard3_c15`: entries `1273` to `1276` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g3 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 5, 7, 8, 9], [0, 7, 14, 9, 10, 3, 8]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 7, 8, 9], [0, 1, 4, 5, 7, 8, 9]⟩,
  ⟨7, 0, 0, [0, 2, 4, 5, 7, 8, 9], [0, 1, 4, 3, 10, 9, 8]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 7, 8, 9], [0, 6, 13, 8, 9, 5, 7]⟩
]

/-- Group `4` of `modelsShard3_c15`: entries `1277` to `1280` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 8, 9], [0, 1, 5, 4, 7, 6, 10]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 8, 9], [0, 3, 4, 5, 7, 8, 9]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 7, 8, 9], [0, 11, 13, 8, 9, 5, 7]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 7, 8, 9], [0, 8, 13, 11, 12, 7, 5]⟩
]

/-- Group `5` of `modelsShard3_c15`: entries `1281` to `1284` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g5 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 6, 7, 8, 9], [0, 1, 3, 6, 7, 8, 9]⟩,
  ⟨7, 0, 0, [0, 2, 3, 6, 7, 8, 9], [0, 1, 5, 6, 10, 9, 8]⟩,
  ⟨7, 0, 0, [1, 2, 3, 6, 7, 8, 9], [0, 6, 11, 2, 9, 5, 7]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 7, 8, 9], [0, 1, 4, 6, 7, 8, 9]⟩
]

/-- Group `6` of `modelsShard3_c15`: entries `1285` to `1288` of `enumMode1Models` (`4` models). -/
def modelsShard3_c15_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 6, 7, 8, 9], [0, 1, 4, 6, 10, 9, 8]⟩,
  ⟨7, 0, 0, [1, 2, 4, 6, 7, 8, 9], [0, 6, 13, 2, 9, 5, 7]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 8, 9], [0, 3, 4, 6, 7, 8, 9]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 8, 9], [0, 4, 3, 9, 8, 7, 6]⟩
]

/-- Group `7` of `modelsShard3_c15`: entries `1289` to `1291` of `enumMode1Models` (`3` models). -/
def modelsShard3_c15_g7 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 4, 6, 7, 8, 9], [0, 11, 13, 2, 9, 5, 7]⟩,
  ⟨7, 0, 0, [2, 3, 4, 6, 7, 8, 9], [0, 8, 13, 2, 12, 7, 5]⟩,
  ⟨7, 0, 0, [0, 2, 5, 6, 7, 8, 9], [0, 1, 3, 6, 10, 9, 8]⟩
]

/-- Chunk `15` of `modelsShard3`: entries `1261` to `1291` of `enumMode1Models` (`31` models), in the `8` groups `modelsShard3_c15_g0 ++ … ++ modelsShard3_c15_g7`.
The theorem `certsShard3_c15_ok` in `Cert3/Part6.lean` checks it with `checkModelList`. -/
def modelsShard3_c15 : List ModelSpec :=
  modelsShard3_c15_g0 ++ modelsShard3_c15_g1 ++ modelsShard3_c15_g2 ++ modelsShard3_c15_g3 ++ modelsShard3_c15_g4 ++ modelsShard3_c15_g5 ++ modelsShard3_c15_g6 ++ modelsShard3_c15_g7

/-- Group `0` of `modelsShard3_c16`: entries `1292` to `1295` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g0 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 5, 6, 7, 8, 9], [0, 3, 5, 6, 7, 8, 9]⟩,
  ⟨7, 0, 0, [1, 3, 5, 6, 7, 8, 9], [0, 11, 8, 2, 9, 5, 7]⟩,
  ⟨7, 0, 0, [2, 3, 5, 6, 7, 8, 9], [0, 8, 11, 2, 12, 7, 5]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 8, 9], [0, 3, 4, 9, 10, 6, 7]⟩
]

/-- Group `1` of `modelsShard3_c16`: entries `1296` to `1299` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 8, 9], [0, 4, 3, 6, 10, 9, 8]⟩,
  ⟨7, 0, 0, [1, 4, 5, 6, 7, 8, 9], [0, 13, 8, 2, 9, 5, 7]⟩,
  ⟨7, 0, 0, [2, 4, 5, 6, 7, 8, 9], [0, 13, 11, 2, 12, 7, 5]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 7, 8, 9], [0, 6, 11, 9, 10, 3, 12]⟩
]

/-- Group `2` of `modelsShard3_c16`: entries `1300` to `1303` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g2 : List ModelSpec := [
  ⟨7, 0, 0, [3, 4, 5, 6, 7, 8, 9], [0, 7, 14, 10, 6, 1, 13]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 7, 10], [0, 1, 2, 3, 4, 7, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 7, 10], [0, 1, 2, 3, 5, 7, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 7, 10], [0, 1, 3, 4, 5, 7, 10]⟩
]

/-- Group `3` of `modelsShard3_c16`: entries `1304` to `1307` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g3 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 7, 10], [0, 6, 11, 13, 8, 9, 12]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 7, 10], [0, 1, 2, 4, 6, 7, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 7, 10], [0, 1, 3, 4, 6, 7, 10]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 7, 10], [0, 1, 5, 4, 6, 10, 7]⟩
]

/-- Group `4` of `modelsShard3_c16`: entries `1308` to `1311` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 7, 10], [0, 3, 4, 5, 8, 9, 7]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 7, 10], [0, 6, 11, 13, 2, 9, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 7, 10], [0, 8, 12, 14, 1, 6, 13]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 6, 7, 10], [0, 1, 3, 5, 6, 7, 10]⟩
]

/-- Group `5` of `modelsShard3_c16`: entries `1312` to `1315` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g5 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 7, 10], [0, 3, 4, 5, 6, 7, 10]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 6, 7, 10], [0, 11, 13, 8, 2, 9, 12]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 7, 8, 10], [0, 1, 2, 3, 7, 8, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 7, 8, 10], [0, 1, 2, 4, 7, 8, 10]⟩
]

/-- Group `6` of `modelsShard3_c16`: entries `1316` to `1319` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 4, 7, 8, 10], [0, 1, 3, 4, 7, 8, 10]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 7, 8, 10], [0, 6, 11, 13, 9, 5, 12]⟩,
  ⟨7, 0, 0, [0, 1, 2, 5, 7, 8, 10], [0, 1, 2, 5, 7, 8, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 7, 8, 10], [0, 1, 3, 5, 7, 8, 10]⟩
]

/-- Group `7` of `modelsShard3_c16`: entries `1320` to `1323` of `enumMode1Models` (`4` models). -/
def modelsShard3_c16_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 5, 7, 8, 10], [0, 1, 5, 3, 10, 9, 7]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 7, 8, 10], [0, 6, 11, 8, 9, 5, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 7, 8, 10], [0, 1, 4, 5, 7, 8, 10]⟩,
  ⟨7, 0, 0, [0, 2, 4, 5, 7, 8, 10], [0, 1, 4, 3, 10, 9, 7]⟩
]

/-- Chunk `16` of `modelsShard3`: entries `1292` to `1323` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c16_g0 ++ … ++ modelsShard3_c16_g7`.
The theorem `certsShard3_c16_ok` in `Cert3/Part6.lean` checks it with `checkModelList`. -/
def modelsShard3_c16 : List ModelSpec :=
  modelsShard3_c16_g0 ++ modelsShard3_c16_g1 ++ modelsShard3_c16_g2 ++ modelsShard3_c16_g3 ++ modelsShard3_c16_g4 ++ modelsShard3_c16_g5 ++ modelsShard3_c16_g6 ++ modelsShard3_c16_g7

/-- Group `0` of `modelsShard3_c17`: entries `1324` to `1327` of `enumMode1Models` (`4` models). -/
def modelsShard3_c17_g0 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 4, 5, 7, 8, 10], [0, 6, 13, 8, 9, 5, 12]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 8, 10], [0, 3, 4, 5, 7, 8, 10]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 7, 8, 10], [0, 11, 13, 8, 9, 5, 12]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 7, 8, 10], [0, 8, 13, 11, 12, 7, 9]⟩
]

/-- Group `1` of `modelsShard3_c17`: entries `1328` to `1331` of `enumMode1Models` (`4` models). -/
def modelsShard3_c17_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 6, 7, 8, 10], [0, 1, 2, 6, 7, 8, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 6, 7, 8, 10], [0, 1, 3, 6, 7, 8, 10]⟩,
  ⟨7, 0, 0, [1, 2, 3, 6, 7, 8, 10], [0, 6, 11, 2, 9, 5, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 7, 8, 10], [0, 1, 4, 6, 7, 8, 10]⟩
]

/-- Group `2` of `modelsShard3_c17`: entries `1332` to `1335` of `enumMode1Models` (`4` models). -/
def modelsShard3_c17_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 6, 7, 8, 10], [0, 1, 4, 6, 10, 9, 7]⟩,
  ⟨7, 0, 0, [1, 2, 4, 6, 7, 8, 10], [0, 6, 13, 2, 9, 5, 12]⟩,
  ⟨7, 0, 0, [1, 3, 4, 6, 7, 8, 10], [0, 11, 13, 2, 9, 5, 12]⟩,
  ⟨7, 0, 0, [0, 1, 5, 6, 7, 8, 10], [0, 1, 5, 6, 7, 8, 10]⟩
]

/-- Group `3` of `modelsShard3_c17`: entries `1336` to `1339` of `enumMode1Models` (`4` models). -/
def modelsShard3_c17_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 5, 6, 7, 8, 10], [0, 1, 3, 6, 10, 9, 7]⟩,
  ⟨7, 0, 0, [1, 2, 5, 6, 7, 8, 10], [0, 6, 8, 2, 9, 5, 12]⟩,
  ⟨7, 0, 0, [0, 3, 5, 6, 7, 8, 10], [0, 3, 5, 6, 7, 8, 10]⟩,
  ⟨7, 0, 0, [1, 3, 5, 6, 7, 8, 10], [0, 11, 8, 2, 9, 5, 12]⟩
]

/-- Group `4` of `modelsShard3_c17`: entries `1340` to `1343` of `enumMode1Models` (`4` models). -/
def modelsShard3_c17_g4 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 5, 6, 7, 8, 10], [0, 8, 11, 2, 12, 7, 9]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 8, 10], [0, 3, 4, 9, 10, 6, 8]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 8, 10], [0, 4, 3, 6, 10, 9, 7]⟩,
  ⟨7, 0, 0, [1, 4, 5, 6, 7, 8, 10], [0, 13, 8, 2, 9, 5, 12]⟩
]

/-- Group `5` of `modelsShard3_c17`: entries `1344` to `1347` of `enumMode1Models` (`4` models). -/
def modelsShard3_c17_g5 : List ModelSpec := [
  ⟨7, 0, 0, [2, 4, 5, 6, 7, 8, 10], [0, 13, 11, 2, 12, 7, 9]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 7, 8, 10], [0, 7, 14, 10, 6, 1, 4]⟩,
  ⟨7, 0, 0, [0, 1, 2, 7, 8, 9, 10], [0, 1, 2, 7, 8, 9, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 7, 8, 9, 10], [0, 1, 3, 7, 8, 9, 10]⟩
]

/-- Group `6` of `modelsShard3_c17`: entry `1348` of `enumMode1Models` (`1` model). -/
def modelsShard3_c17_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 7, 8, 9, 10], [0, 1, 5, 10, 9, 8, 7]⟩
]

/-- Chunk `17` of `modelsShard3`: entries `1324` to `1348` of `enumMode1Models` (`25` models), in the `7` groups `modelsShard3_c17_g0 ++ … ++ modelsShard3_c17_g6`.
The theorem `certsShard3_c17_ok` in `Cert3/Part7.lean` checks it with `checkModelList`. -/
def modelsShard3_c17 : List ModelSpec :=
  modelsShard3_c17_g0 ++ modelsShard3_c17_g1 ++ modelsShard3_c17_g2 ++ modelsShard3_c17_g3 ++ modelsShard3_c17_g4 ++ modelsShard3_c17_g5 ++ modelsShard3_c17_g6

/-- Group `0` of `modelsShard3_c18`: entries `1349` to `1352` of `enumMode1Models` (`4` models). -/
def modelsShard3_c18_g0 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 7, 8, 9, 10], [0, 6, 11, 9, 5, 7, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 7, 8, 9, 10], [0, 8, 12, 6, 2, 9, 13]⟩,
  ⟨7, 0, 0, [0, 1, 4, 7, 8, 9, 10], [0, 1, 4, 7, 8, 9, 10]⟩,
  ⟨7, 0, 0, [1, 2, 4, 7, 8, 9, 10], [0, 6, 13, 9, 5, 7, 12]⟩
]

/-- Group `1` of `modelsShard3_c18`: entries `1353` to `1356` of `enumMode1Models` (`4` models). -/
def modelsShard3_c18_g1 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 4, 7, 8, 9, 10], [0, 11, 13, 9, 5, 7, 12]⟩,
  ⟨7, 0, 0, [2, 3, 4, 7, 8, 9, 10], [0, 8, 13, 12, 7, 5, 9]⟩,
  ⟨7, 0, 0, [0, 3, 5, 7, 8, 9, 10], [0, 3, 5, 7, 8, 9, 10]⟩,
  ⟨7, 0, 0, [1, 3, 5, 7, 8, 9, 10], [0, 11, 8, 9, 5, 7, 12]⟩
]

/-- Group `2` of `modelsShard3_c18`: entries `1357` to `1360` of `enumMode1Models` (`4` models). -/
def modelsShard3_c18_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 6, 7, 8, 9, 10], [0, 1, 6, 7, 8, 9, 10]⟩,
  ⟨7, 0, 0, [1, 2, 6, 7, 8, 9, 10], [0, 6, 1, 8, 3, 10, 11]⟩,
  ⟨7, 0, 0, [0, 3, 6, 7, 8, 9, 10], [0, 3, 6, 7, 8, 9, 10]⟩,
  ⟨7, 0, 0, [0, 3, 6, 7, 8, 9, 10], [0, 3, 7, 6, 10, 9, 8]⟩
]

/-- Group `3` of `modelsShard3_c18`: entries `1361` to `1364` of `enumMode1Models` (`4` models). -/
def modelsShard3_c18_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 6, 7, 8, 9, 10], [0, 4, 8, 9, 10, 6, 7]⟩,
  ⟨7, 0, 0, [1, 3, 6, 7, 8, 9, 10], [0, 11, 2, 9, 5, 7, 12]⟩,
  ⟨7, 0, 0, [2, 3, 6, 7, 8, 9, 10], [0, 8, 2, 12, 7, 5, 9]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 9, 10], [0, 3, 9, 8, 7, 6, 10]⟩
]

/-- Group `4` of `modelsShard3_c18`: entries `1365` to `1368` of `enumMode1Models` (`4` models). -/
def modelsShard3_c18_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 9, 10], [0, 3, 9, 10, 6, 7, 8]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 9, 10], [0, 4, 6, 7, 8, 9, 10]⟩,
  ⟨7, 0, 0, [1, 4, 6, 7, 8, 9, 10], [0, 13, 2, 9, 5, 7, 12]⟩,
  ⟨7, 0, 0, [3, 4, 6, 7, 8, 9, 10], [0, 7, 9, 8, 3, 14, 5]⟩
]

/-- Group `5` of `modelsShard3_c18`: entries `1369` to `1372` of `enumMode1Models` (`4` models). -/
def modelsShard3_c18_g5 : List ModelSpec := [
  ⟨7, 0, 0, [3, 4, 6, 7, 8, 9, 10], [0, 7, 10, 6, 1, 13, 4]⟩,
  ⟨7, 0, 0, [3, 5, 6, 7, 8, 9, 10], [0, 14, 7, 6, 2, 15, 4]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 5, 11], [0, 1, 2, 3, 4, 5, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 6, 11], [0, 1, 2, 3, 4, 6, 11]⟩
]

/-- Group `6` of `modelsShard3_c18`: entries `1373` to `1374` of `enumMode1Models` (`2` models). -/
def modelsShard3_c18_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 6, 11], [0, 1, 2, 4, 5, 6, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 6, 11], [0, 1, 3, 4, 5, 6, 11]⟩
]

/-- Chunk `18` of `modelsShard3`: entries `1349` to `1374` of `enumMode1Models` (`26` models), in the `7` groups `modelsShard3_c18_g0 ++ … ++ modelsShard3_c18_g6`.
The theorem `certsShard3_c18_ok` in `Cert3/Part7.lean` checks it with `checkModelList`. -/
def modelsShard3_c18 : List ModelSpec :=
  modelsShard3_c18_g0 ++ modelsShard3_c18_g1 ++ modelsShard3_c18_g2 ++ modelsShard3_c18_g3 ++ modelsShard3_c18_g4 ++ modelsShard3_c18_g5 ++ modelsShard3_c18_g6

/-- Group `0` of `modelsShard3_c19`: entries `1375` to `1378` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g0 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 6, 11], [0, 6, 11, 13, 8, 2, 3]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 7, 11], [0, 1, 2, 3, 4, 7, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 5, 7, 11], [0, 1, 2, 4, 5, 7, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 7, 11], [0, 1, 3, 4, 5, 7, 11]⟩
]

/-- Group `1` of `modelsShard3_c19`: entries `1379` to `1382` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 7, 11], [0, 1, 5, 4, 3, 10, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 7, 11], [0, 6, 11, 13, 8, 9, 3]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 7, 11], [0, 1, 2, 4, 6, 7, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 7, 11], [0, 1, 3, 4, 6, 7, 11]⟩
]

/-- Group `2` of `modelsShard3_c19`: entries `1383` to `1386` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 7, 11], [0, 1, 5, 4, 6, 10, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 7, 11], [0, 6, 11, 13, 2, 9, 3]⟩,
  ⟨7, 0, 0, [0, 2, 4, 5, 6, 7, 11], [0, 1, 4, 3, 6, 10, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 6, 7, 11], [0, 6, 13, 8, 2, 9, 3]⟩
]

/-- Group `3` of `modelsShard3_c19`: entries `1387` to `1390` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 7, 11], [0, 3, 2, 1, 7, 6, 13]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 7, 11], [0, 3, 4, 5, 6, 7, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 6, 7, 11], [0, 11, 13, 8, 2, 9, 3]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 6, 7, 11], [0, 8, 13, 11, 2, 12, 10]⟩
]

/-- Group `4` of `modelsShard3_c19`: entries `1391` to `1394` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 8, 11], [0, 1, 2, 3, 4, 8, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 5, 8, 11], [0, 1, 2, 3, 5, 8, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 8, 11], [0, 1, 3, 4, 5, 8, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 5, 8, 11], [0, 1, 5, 4, 3, 9, 12]⟩
]

/-- Group `5` of `modelsShard3_c19`: entries `1395` to `1398` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g5 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 8, 11], [0, 6, 11, 13, 8, 5, 3]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 8, 11], [0, 1, 2, 4, 6, 8, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 8, 11], [0, 4, 3, 1, 10, 7, 15]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 8, 11], [0, 1, 3, 4, 6, 8, 11]⟩
]

/-- Group `6` of `modelsShard3_c19`: entries `1399` to `1402` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 8, 11], [0, 1, 5, 4, 6, 9, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 6, 8, 11], [0, 6, 11, 13, 2, 5, 3]⟩,
  ⟨7, 0, 0, [0, 2, 3, 5, 6, 8, 11], [0, 1, 5, 3, 6, 9, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 6, 8, 11], [0, 1, 4, 5, 6, 8, 11]⟩
]

/-- Group `7` of `modelsShard3_c19`: entries `1403` to `1406` of `enumMode1Models` (`4` models). -/
def modelsShard3_c19_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 5, 6, 8, 11], [0, 1, 4, 3, 6, 9, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 6, 8, 11], [0, 6, 13, 8, 2, 5, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 8, 11], [0, 3, 2, 1, 7, 10, 13]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 8, 11], [0, 3, 4, 5, 6, 8, 11]⟩
]

/-- Chunk `19` of `modelsShard3`: entries `1375` to `1406` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c19_g0 ++ … ++ modelsShard3_c19_g7`.
The theorem `certsShard3_c19_ok` in `Cert3/Part7.lean` checks it with `checkModelList`. -/
def modelsShard3_c19 : List ModelSpec :=
  modelsShard3_c19_g0 ++ modelsShard3_c19_g1 ++ modelsShard3_c19_g2 ++ modelsShard3_c19_g3 ++ modelsShard3_c19_g4 ++ modelsShard3_c19_g5 ++ modelsShard3_c19_g6 ++ modelsShard3_c19_g7

/-- Group `0` of `modelsShard3_c20`: entries `1407` to `1410` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g0 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 4, 5, 6, 8, 11], [0, 11, 13, 8, 2, 5, 3]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 6, 8, 11], [0, 8, 13, 11, 2, 7, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 7, 8, 11], [0, 1, 2, 3, 7, 8, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 7, 8, 11], [0, 1, 2, 4, 7, 8, 11]⟩
]

/-- Group `1` of `modelsShard3_c20`: entries `1411` to `1414` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 4, 7, 8, 11], [0, 1, 3, 4, 7, 8, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 7, 8, 11], [0, 1, 5, 4, 10, 9, 12]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 7, 8, 11], [0, 1, 3, 5, 7, 8, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 5, 7, 8, 11], [0, 1, 5, 3, 10, 9, 12]⟩
]

/-- Group `2` of `modelsShard3_c20`: entries `1415` to `1418` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g2 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 5, 7, 8, 11], [0, 6, 11, 8, 9, 5, 3]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 7, 8, 11], [0, 1, 4, 5, 7, 8, 11]⟩,
  ⟨7, 0, 0, [0, 2, 4, 5, 7, 8, 11], [0, 1, 4, 3, 10, 9, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 7, 8, 11], [0, 6, 13, 8, 9, 5, 3]⟩
]

/-- Group `3` of `modelsShard3_c20`: entries `1419` to `1422` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 8, 11], [0, 1, 5, 4, 7, 6, 15]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 8, 11], [0, 3, 2, 1, 6, 10, 13]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 8, 11], [0, 3, 4, 5, 7, 8, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 7, 8, 11], [0, 11, 13, 8, 9, 5, 3]⟩
]

/-- Group `4` of `modelsShard3_c20`: entries `1423` to `1426` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g4 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 4, 5, 7, 8, 11], [0, 8, 13, 11, 12, 7, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 6, 7, 8, 11], [0, 1, 3, 6, 7, 8, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 6, 7, 8, 11], [0, 1, 5, 6, 10, 9, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 7, 8, 11], [0, 1, 4, 6, 7, 8, 11]⟩
]

/-- Group `5` of `modelsShard3_c20`: entries `1427` to `1430` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g5 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 6, 7, 8, 11], [0, 1, 4, 6, 10, 9, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 6, 7, 8, 11], [0, 6, 13, 2, 9, 5, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 8, 11], [0, 3, 2, 7, 6, 10, 13]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 8, 11], [0, 3, 4, 6, 7, 8, 11]⟩
]

/-- Group `6` of `modelsShard3_c20`: entries `1431` to `1434` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 8, 11], [0, 4, 3, 9, 8, 7, 11]⟩,
  ⟨7, 0, 0, [0, 3, 5, 6, 7, 8, 11], [0, 3, 1, 7, 6, 10, 13]⟩,
  ⟨7, 0, 0, [0, 3, 5, 6, 7, 8, 11], [0, 3, 5, 6, 7, 8, 11]⟩,
  ⟨7, 0, 0, [1, 3, 5, 6, 7, 8, 11], [0, 11, 8, 2, 9, 5, 3]⟩
]

/-- Group `7` of `modelsShard3_c20`: entries `1435` to `1438` of `enumMode1Models` (`4` models). -/
def modelsShard3_c20_g7 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 5, 6, 7, 8, 11], [0, 8, 11, 2, 12, 7, 10]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 8, 11], [0, 1, 2, 10, 6, 7, 15]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 8, 11], [0, 4, 3, 6, 10, 9, 12]⟩,
  ⟨7, 0, 0, [1, 4, 5, 6, 7, 8, 11], [0, 13, 8, 2, 9, 5, 3]⟩
]

/-- Chunk `20` of `modelsShard3`: entries `1407` to `1438` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c20_g0 ++ … ++ modelsShard3_c20_g7`.
The theorem `certsShard3_c20_ok` in `Cert3/Part8.lean` checks it with `checkModelList`. -/
def modelsShard3_c20 : List ModelSpec :=
  modelsShard3_c20_g0 ++ modelsShard3_c20_g1 ++ modelsShard3_c20_g2 ++ modelsShard3_c20_g3 ++ modelsShard3_c20_g4 ++ modelsShard3_c20_g5 ++ modelsShard3_c20_g6 ++ modelsShard3_c20_g7

/-- Group `0` of `modelsShard3_c21`: entries `1439` to `1442` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g0 : List ModelSpec := [
  ⟨7, 0, 0, [2, 4, 5, 6, 7, 8, 11], [0, 13, 11, 2, 12, 7, 10]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 7, 8, 11], [0, 7, 14, 10, 6, 1, 15]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 7, 8, 11], [0, 8, 12, 6, 7, 4, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 9, 11], [0, 1, 2, 3, 4, 9, 11]⟩
]

/-- Group `1` of `modelsShard3_c21`: entries `1443` to `1446` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 9, 11], [0, 1, 3, 4, 5, 9, 11]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 9, 11], [0, 6, 11, 13, 8, 7, 3]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 9, 11], [0, 1, 2, 4, 6, 9, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 9, 11], [0, 3, 4, 1, 10, 7, 14]⟩
]

/-- Group `2` of `modelsShard3_c21`: entries `1447` to `1450` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 9, 11], [0, 1, 3, 4, 6, 9, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 7, 9, 11], [0, 1, 2, 3, 7, 9, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 7, 9, 11], [0, 1, 2, 4, 7, 9, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 7, 9, 11], [0, 1, 3, 4, 7, 9, 11]⟩
]

/-- Group `3` of `modelsShard3_c21`: entries `1451` to `1454` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 3, 4, 7, 9, 11], [0, 1, 5, 4, 10, 8, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 7, 9, 11], [0, 6, 11, 13, 9, 7, 3]⟩,
  ⟨7, 0, 0, [0, 1, 3, 5, 7, 9, 11], [0, 1, 3, 5, 7, 9, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 5, 7, 9, 11], [0, 1, 5, 3, 10, 8, 12]⟩
]

/-- Group `4` of `modelsShard3_c21`: entries `1455` to `1458` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g4 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 5, 7, 9, 11], [0, 6, 11, 8, 9, 7, 3]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 7, 9, 11], [0, 8, 12, 10, 6, 9, 4]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 9, 11], [0, 1, 5, 4, 7, 10, 15]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 9, 11], [0, 3, 4, 5, 7, 9, 11]⟩
]

/-- Group `5` of `modelsShard3_c21`: entries `1459` to `1462` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g5 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 4, 5, 7, 9, 11], [0, 11, 13, 8, 9, 7, 3]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 7, 9, 11], [0, 8, 13, 11, 12, 5, 10]⟩,
  ⟨7, 0, 0, [0, 2, 4, 6, 7, 9, 11], [0, 1, 4, 6, 10, 8, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 6, 7, 9, 11], [0, 6, 13, 2, 9, 7, 3]⟩
]

/-- Group `6` of `modelsShard3_c21`: entries `1463` to `1466` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 9, 11], [0, 3, 4, 6, 7, 9, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 9, 11], [0, 4, 3, 9, 8, 6, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 6, 7, 9, 11], [0, 11, 13, 2, 9, 7, 3]⟩,
  ⟨7, 0, 0, [2, 3, 4, 6, 7, 9, 11], [0, 8, 13, 2, 12, 5, 10]⟩
]

/-- Group `7` of `modelsShard3_c21`: entries `1467` to `1470` of `enumMode1Models` (`4` models). -/
def modelsShard3_c21_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 5, 6, 7, 9, 11], [0, 3, 5, 6, 7, 9, 11]⟩,
  ⟨7, 0, 0, [0, 3, 5, 6, 7, 9, 11], [0, 4, 1, 9, 8, 6, 11]⟩,
  ⟨7, 0, 0, [1, 3, 5, 6, 7, 9, 11], [0, 11, 8, 2, 9, 7, 3]⟩,
  ⟨7, 0, 0, [2, 3, 5, 6, 7, 9, 11], [0, 8, 11, 2, 12, 5, 10]⟩
]

/-- Chunk `21` of `modelsShard3`: entries `1439` to `1470` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c21_g0 ++ … ++ modelsShard3_c21_g7`.
The theorem `certsShard3_c21_ok` in `Cert3/Part8.lean` checks it with `checkModelList`. -/
def modelsShard3_c21 : List ModelSpec :=
  modelsShard3_c21_g0 ++ modelsShard3_c21_g1 ++ modelsShard3_c21_g2 ++ modelsShard3_c21_g3 ++ modelsShard3_c21_g4 ++ modelsShard3_c21_g5 ++ modelsShard3_c21_g6 ++ modelsShard3_c21_g7

/-- Group `0` of `modelsShard3_c22`: entries `1471` to `1474` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g0 : List ModelSpec := [
  ⟨7, 0, 0, [2, 4, 5, 6, 7, 9, 11], [0, 13, 11, 2, 12, 5, 10]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 7, 9, 11], [0, 7, 14, 10, 6, 13, 15]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 8, 9, 11], [0, 1, 3, 4, 8, 9, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 8, 9, 11], [0, 1, 5, 4, 9, 8, 12]⟩
]

/-- Group `1` of `modelsShard3_c22`: entries `1475` to `1478` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g1 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 8, 9, 11], [0, 6, 11, 13, 5, 7, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 8, 9, 11], [0, 1, 5, 4, 6, 10, 15]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 8, 9, 11], [0, 3, 4, 5, 8, 9, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 8, 9, 11], [0, 11, 13, 8, 5, 7, 3]⟩
]

/-- Group `2` of `modelsShard3_c22`: entries `1479` to `1482` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g2 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 4, 5, 8, 9, 11], [0, 8, 13, 11, 7, 5, 10]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 8, 9, 11], [0, 1, 4, 6, 8, 9, 11]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 8, 9, 11], [0, 3, 5, 8, 10, 6, 12]⟩,
  ⟨7, 0, 0, [0, 2, 4, 6, 8, 9, 11], [0, 1, 4, 6, 9, 8, 12]⟩
]

/-- Group `3` of `modelsShard3_c22`: entries `1483` to `1486` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g3 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 4, 6, 8, 9, 11], [0, 6, 13, 2, 5, 7, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 8, 9, 11], [0, 3, 4, 6, 8, 9, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 8, 9, 11], [0, 4, 3, 9, 7, 6, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 6, 8, 9, 11], [0, 11, 13, 2, 5, 7, 3]⟩
]

/-- Group `4` of `modelsShard3_c22`: entries `1487` to `1490` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g4 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 4, 6, 8, 9, 11], [0, 8, 13, 2, 7, 5, 10]⟩,
  ⟨7, 0, 0, [1, 4, 5, 6, 8, 9, 11], [0, 13, 8, 2, 5, 7, 3]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 8, 9, 11], [0, 7, 14, 10, 1, 13, 15]⟩,
  ⟨7, 0, 0, [3, 4, 5, 6, 8, 9, 11], [0, 8, 12, 6, 4, 13, 11]⟩
]

/-- Group `5` of `modelsShard3_c22`: entries `1491` to `1494` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g5 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 4, 7, 8, 9, 11], [0, 1, 4, 7, 8, 9, 11]⟩,
  ⟨7, 0, 0, [0, 2, 4, 7, 8, 9, 11], [0, 1, 4, 10, 9, 8, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 7, 8, 9, 11], [0, 6, 13, 9, 5, 7, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 7, 8, 9, 11], [0, 1, 5, 7, 6, 10, 15]⟩
]

/-- Group `6` of `modelsShard3_c22`: entries `1495` to `1498` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 7, 8, 9, 11], [0, 3, 4, 7, 8, 9, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 7, 8, 9, 11], [0, 4, 3, 8, 7, 6, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 7, 8, 9, 11], [0, 11, 13, 9, 5, 7, 3]⟩,
  ⟨7, 0, 0, [0, 3, 5, 7, 8, 9, 11], [0, 1, 4, 7, 6, 10, 15]⟩
]

/-- Group `7` of `modelsShard3_c22`: entries `1499` to `1502` of `enumMode1Models` (`4` models). -/
def modelsShard3_c22_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 5, 7, 8, 9, 11], [0, 3, 5, 7, 8, 9, 11]⟩,
  ⟨7, 0, 0, [2, 3, 5, 7, 8, 9, 11], [0, 8, 11, 12, 7, 5, 10]⟩,
  ⟨7, 0, 0, [0, 4, 5, 7, 8, 9, 11], [0, 3, 4, 10, 6, 7, 13]⟩,
  ⟨7, 0, 0, [0, 4, 5, 7, 8, 9, 11], [0, 4, 3, 10, 9, 8, 12]⟩
]

/-- Chunk `22` of `modelsShard3`: entries `1471` to `1502` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c22_g0 ++ … ++ modelsShard3_c22_g7`.
The theorem `certsShard3_c22_ok` in `Cert3/Part9.lean` checks it with `checkModelList`. -/
def modelsShard3_c22 : List ModelSpec :=
  modelsShard3_c22_g0 ++ modelsShard3_c22_g1 ++ modelsShard3_c22_g2 ++ modelsShard3_c22_g3 ++ modelsShard3_c22_g4 ++ modelsShard3_c22_g5 ++ modelsShard3_c22_g6 ++ modelsShard3_c22_g7

/-- Group `0` of `modelsShard3_c23`: entries `1503` to `1506` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g0 : List ModelSpec := [
  ⟨7, 0, 0, [2, 4, 5, 7, 8, 9, 11], [0, 13, 11, 12, 7, 5, 10]⟩,
  ⟨7, 0, 0, [3, 4, 5, 7, 8, 9, 11], [0, 7, 14, 6, 1, 13, 15]⟩,
  ⟨7, 0, 0, [3, 4, 5, 7, 8, 9, 11], [0, 8, 13, 9, 2, 12, 14]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 9, 11], [0, 3, 9, 8, 7, 6, 11]⟩
]

/-- Group `1` of `modelsShard3_c23`: entries `1507` to `1510` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 9, 11], [0, 4, 6, 7, 8, 9, 11]⟩,
  ⟨7, 0, 0, [1, 4, 6, 7, 8, 9, 11], [0, 13, 2, 9, 5, 7, 3]⟩,
  ⟨7, 0, 0, [2, 4, 6, 7, 8, 9, 11], [0, 13, 2, 12, 7, 5, 10]⟩,
  ⟨7, 0, 0, [3, 4, 6, 7, 8, 9, 11], [0, 7, 9, 8, 3, 14, 11]⟩
]

/-- Group `2` of `modelsShard3_c23`: entries `1511` to `1514` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g2 : List ModelSpec := [
  ⟨7, 0, 0, [3, 4, 6, 7, 8, 9, 11], [0, 7, 10, 6, 1, 13, 15]⟩,
  ⟨7, 0, 0, [4, 5, 6, 7, 8, 9, 11], [0, 7, 14, 5, 9, 8, 12]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 10, 11], [0, 1, 2, 3, 4, 10, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 10, 11], [0, 1, 3, 4, 5, 10, 11]⟩
]

/-- Group `3` of `modelsShard3_c23`: entries `1515` to `1518` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g3 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 10, 11], [0, 1, 2, 4, 6, 10, 11]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 7, 10, 11], [0, 1, 3, 4, 7, 10, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 7, 10, 11], [0, 1, 5, 4, 10, 7, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 7, 10, 11], [0, 6, 11, 13, 9, 12, 3]⟩
]

/-- Group `4` of `modelsShard3_c23`: entries `1519` to `1522` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 10, 11], [0, 3, 4, 5, 7, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 7, 10, 11], [0, 11, 13, 8, 9, 12, 3]⟩,
  ⟨7, 0, 0, [2, 3, 4, 5, 7, 10, 11], [0, 8, 13, 11, 12, 9, 10]⟩,
  ⟨7, 0, 0, [0, 2, 4, 6, 7, 10, 11], [0, 1, 4, 6, 10, 7, 12]⟩
]

/-- Group `5` of `modelsShard3_c23`: entries `1523` to `1526` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g5 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 4, 6, 7, 10, 11], [0, 6, 13, 2, 9, 12, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 10, 11], [0, 3, 4, 6, 7, 10, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 10, 11], [0, 4, 3, 9, 8, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 6, 7, 10, 11], [0, 11, 13, 2, 9, 12, 3]⟩
]

/-- Group `6` of `modelsShard3_c23`: entries `1527` to `1530` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g6 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 4, 6, 7, 10, 11], [0, 8, 13, 2, 12, 9, 10]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 8, 10, 11], [0, 1, 3, 4, 8, 10, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 8, 10, 11], [0, 1, 5, 4, 9, 7, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 4, 8, 10, 11], [0, 6, 11, 13, 5, 12, 3]⟩
]

/-- Group `7` of `modelsShard3_c23`: entries `1531` to `1534` of `enumMode1Models` (`4` models). -/
def modelsShard3_c23_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 5, 8, 10, 11], [0, 1, 3, 5, 8, 10, 11]⟩,
  ⟨7, 0, 0, [0, 2, 3, 5, 8, 10, 11], [0, 1, 5, 3, 9, 7, 12]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 8, 10, 11], [0, 6, 11, 8, 5, 12, 3]⟩,
  ⟨7, 0, 0, [1, 2, 3, 5, 8, 10, 11], [0, 7, 13, 10, 1, 14, 3]⟩
]

/-- Chunk `23` of `modelsShard3`: entries `1503` to `1534` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c23_g0 ++ … ++ modelsShard3_c23_g7`.
The theorem `certsShard3_c23_ok` in `Cert3/Part9.lean` checks it with `checkModelList`. -/
def modelsShard3_c23 : List ModelSpec :=
  modelsShard3_c23_g0 ++ modelsShard3_c23_g1 ++ modelsShard3_c23_g2 ++ modelsShard3_c23_g3 ++ modelsShard3_c23_g4 ++ modelsShard3_c23_g5 ++ modelsShard3_c23_g6 ++ modelsShard3_c23_g7

/-- Group `0` of `modelsShard3_c24`: entries `1535` to `1538` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g0 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 5, 8, 10, 11], [0, 8, 13, 6, 4, 12, 2]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 8, 10, 11], [0, 3, 4, 5, 8, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 8, 10, 11], [0, 11, 13, 8, 5, 12, 3]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 8, 10, 11], [0, 1, 4, 6, 8, 10, 11]⟩
]

/-- Group `1` of `modelsShard3_c24`: entries `1539` to `1542` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g1 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 4, 6, 8, 10, 11], [0, 6, 13, 2, 5, 12, 3]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 8, 10, 11], [0, 3, 4, 6, 8, 10, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 8, 10, 11], [0, 4, 3, 9, 7, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 4, 6, 8, 10, 11], [0, 11, 13, 2, 5, 12, 3]⟩
]

/-- Group `2` of `modelsShard3_c24`: entries `1543` to `1546` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g2 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 4, 6, 8, 10, 11], [0, 8, 13, 2, 7, 9, 10]⟩,
  ⟨7, 0, 0, [0, 3, 5, 6, 8, 10, 11], [0, 1, 4, 9, 6, 8, 15]⟩,
  ⟨7, 0, 0, [0, 3, 5, 6, 8, 10, 11], [0, 3, 5, 6, 8, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 5, 6, 8, 10, 11], [0, 11, 8, 2, 5, 12, 3]⟩
]

/-- Group `3` of `modelsShard3_c24`: entries `1547` to `1550` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g3 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 5, 6, 8, 10, 11], [0, 8, 11, 2, 7, 9, 10]⟩,
  ⟨7, 0, 0, [0, 1, 4, 7, 8, 10, 11], [0, 1, 4, 7, 8, 10, 11]⟩,
  ⟨7, 0, 0, [0, 2, 4, 7, 8, 10, 11], [0, 1, 4, 10, 9, 7, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 7, 8, 10, 11], [0, 6, 13, 9, 5, 12, 3]⟩
]

/-- Group `4` of `modelsShard3_c24`: entries `1551` to `1554` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g4 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 4, 7, 8, 10, 11], [0, 11, 13, 9, 5, 12, 3]⟩,
  ⟨7, 0, 0, [0, 3, 5, 7, 8, 10, 11], [0, 3, 5, 7, 8, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 5, 7, 8, 10, 11], [0, 11, 8, 9, 5, 12, 3]⟩,
  ⟨7, 0, 0, [2, 3, 5, 7, 8, 10, 11], [0, 8, 11, 12, 7, 9, 10]⟩
]

/-- Group `5` of `modelsShard3_c24`: entries `1555` to `1558` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g5 : List ModelSpec := [
  ⟨7, 0, 0, [1, 4, 5, 7, 8, 10, 11], [0, 13, 8, 9, 5, 12, 3]⟩,
  ⟨7, 0, 0, [2, 4, 5, 7, 8, 10, 11], [0, 13, 11, 12, 7, 9, 10]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 10, 11], [0, 3, 9, 8, 7, 10, 11]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 8, 10, 11], [0, 4, 6, 7, 8, 10, 11]⟩
]

/-- Group `6` of `modelsShard3_c24`: entries `1559` to `1562` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g6 : List ModelSpec := [
  ⟨7, 0, 0, [1, 4, 6, 7, 8, 10, 11], [0, 13, 2, 9, 5, 12, 3]⟩,
  ⟨7, 0, 0, [2, 4, 6, 7, 8, 10, 11], [0, 13, 2, 12, 7, 9, 10]⟩,
  ⟨7, 0, 0, [3, 4, 6, 7, 8, 10, 11], [0, 7, 9, 8, 3, 5, 11]⟩,
  ⟨7, 0, 0, [3, 4, 6, 7, 8, 10, 11], [0, 7, 10, 6, 1, 4, 15]⟩
]

/-- Group `7` of `modelsShard3_c24`: entries `1563` to `1566` of `enumMode1Models` (`4` models). -/
def modelsShard3_c24_g7 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 4, 7, 9, 10, 11], [0, 11, 13, 9, 7, 12, 3]⟩,
  ⟨7, 0, 0, [0, 3, 5, 7, 9, 10, 11], [0, 3, 5, 7, 9, 10, 11]⟩,
  ⟨7, 0, 0, [1, 3, 5, 7, 9, 10, 11], [0, 11, 8, 9, 7, 12, 3]⟩,
  ⟨7, 0, 0, [3, 4, 6, 7, 9, 10, 11], [0, 7, 9, 8, 14, 5, 11]⟩
]

/-- Chunk `24` of `modelsShard3`: entries `1535` to `1566` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c24_g0 ++ … ++ modelsShard3_c24_g7`.
The theorem `certsShard3_c24_ok` in `Cert3/Part10.lean` checks it with `checkModelList`. -/
def modelsShard3_c24 : List ModelSpec :=
  modelsShard3_c24_g0 ++ modelsShard3_c24_g1 ++ modelsShard3_c24_g2 ++ modelsShard3_c24_g3 ++ modelsShard3_c24_g4 ++ modelsShard3_c24_g5 ++ modelsShard3_c24_g6 ++ modelsShard3_c24_g7

/-- Group `0` of `modelsShard3_c25`: entries `1567` to `1570` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g0 : List ModelSpec := [
  ⟨7, 0, 0, [3, 4, 6, 7, 9, 10, 11], [0, 7, 10, 6, 13, 4, 15]⟩,
  ⟨7, 0, 0, [3, 4, 6, 7, 9, 10, 11], [0, 8, 10, 9, 12, 3, 14]⟩,
  ⟨7, 0, 0, [1, 3, 4, 8, 9, 10, 11], [0, 11, 13, 5, 7, 12, 3]⟩,
  ⟨7, 0, 0, [0, 3, 5, 8, 9, 10, 11], [0, 3, 5, 8, 9, 10, 11]⟩
]

/-- Group `1` of `modelsShard3_c25`: entries `1571` to `1574` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g1 : List ModelSpec := [
  ⟨7, 0, 0, [1, 3, 5, 8, 9, 10, 11], [0, 11, 8, 5, 7, 12, 3]⟩,
  ⟨7, 0, 0, [1, 3, 5, 8, 9, 10, 11], [0, 13, 10, 1, 6, 14, 3]⟩,
  ⟨7, 0, 0, [2, 3, 5, 8, 9, 10, 11], [0, 8, 11, 7, 5, 9, 10]⟩,
  ⟨7, 0, 0, [2, 3, 5, 8, 9, 10, 11], [0, 8, 14, 9, 5, 7, 6]⟩
]

/-- Group `2` of `modelsShard3_c25`: entries `1575` to `1578` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g2 : List ModelSpec := [
  ⟨7, 0, 0, [3, 4, 6, 8, 9, 10, 11], [0, 7, 9, 3, 14, 5, 11]⟩,
  ⟨7, 0, 0, [3, 4, 6, 8, 9, 10, 11], [0, 7, 10, 1, 13, 4, 15]⟩,
  ⟨7, 0, 0, [3, 4, 6, 8, 9, 10, 11], [0, 8, 6, 4, 13, 1, 11]⟩,
  ⟨7, 0, 0, [3, 5, 6, 8, 9, 10, 11], [0, 11, 6, 4, 15, 2, 12]⟩
]

/-- Group `3` of `modelsShard3_c25`: entries `1579` to `1582` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g3 : List ModelSpec := [
  ⟨7, 0, 0, [3, 5, 6, 8, 9, 10, 11], [0, 14, 7, 2, 15, 4, 13]⟩,
  ⟨7, 0, 0, [1, 3, 7, 8, 9, 10, 11], [0, 11, 6, 1, 8, 15, 4]⟩,
  ⟨7, 0, 0, [1, 3, 7, 8, 9, 10, 11], [0, 11, 9, 5, 7, 12, 3]⟩,
  ⟨7, 0, 0, [3, 5, 7, 8, 9, 10, 11], [0, 14, 6, 1, 13, 4, 15]⟩
]

/-- Group `4` of `modelsShard3_c25`: entries `1583` to `1586` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g4 : List ModelSpec := [
  ⟨7, 0, 0, [4, 6, 7, 8, 9, 10, 11], [0, 13, 1, 6, 10, 4, 15]⟩,
  ⟨7, 0, 0, [4, 6, 7, 8, 9, 10, 11], [0, 14, 3, 8, 9, 5, 11]⟩,
  ⟨7, 0, 0, [0, 1, 2, 3, 4, 11, 12], [0, 1, 2, 3, 4, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 3, 4, 5, 11, 12], [0, 1, 3, 4, 5, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c25`: entries `1587` to `1590` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g5 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 3, 4, 5, 11, 12], [0, 6, 11, 13, 8, 3, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 11, 12], [0, 1, 2, 4, 6, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 11, 12], [0, 3, 4, 1, 10, 14, 15]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 6, 11, 12], [0, 4, 3, 1, 10, 15, 14]⟩
]

/-- Group `6` of `modelsShard3_c25`: entries `1591` to `1594` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g6 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 3, 4, 6, 11, 12], [0, 1, 3, 4, 6, 11, 12]⟩,
  ⟨7, 0, 0, [0, 2, 3, 4, 6, 11, 12], [0, 1, 5, 4, 6, 12, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 11, 12], [0, 1, 2, 3, 7, 14, 13]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 11, 12], [0, 3, 2, 1, 7, 13, 14]⟩
]

/-- Group `7` of `modelsShard3_c25`: entries `1595` to `1598` of `enumMode1Models` (`4` models). -/
def modelsShard3_c25_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 6, 11, 12], [0, 3, 4, 5, 6, 11, 12]⟩,
  ⟨7, 0, 0, [1, 3, 4, 5, 6, 11, 12], [0, 11, 13, 8, 2, 3, 10]⟩,
  ⟨7, 0, 0, [0, 1, 2, 4, 7, 11, 12], [0, 1, 2, 4, 7, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 7, 11, 12], [0, 1, 4, 5, 7, 11, 12]⟩
]

/-- Chunk `25` of `modelsShard3`: entries `1567` to `1598` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c25_g0 ++ … ++ modelsShard3_c25_g7`.
The theorem `certsShard3_c25_ok` in `Cert3/Part10.lean` checks it with `checkModelList`. -/
def modelsShard3_c25 : List ModelSpec :=
  modelsShard3_c25_g0 ++ modelsShard3_c25_g1 ++ modelsShard3_c25_g2 ++ modelsShard3_c25_g3 ++ modelsShard3_c25_g4 ++ modelsShard3_c25_g5 ++ modelsShard3_c25_g6 ++ modelsShard3_c25_g7

/-- Group `0` of `modelsShard3_c26`: entries `1599` to `1602` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g0 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 5, 7, 11, 12], [0, 1, 4, 3, 10, 12, 11]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 7, 11, 12], [0, 6, 13, 8, 9, 3, 10]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 11, 12], [0, 3, 2, 1, 6, 13, 14]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 7, 11, 12], [0, 3, 4, 5, 7, 11, 12]⟩
]

/-- Group `1` of `modelsShard3_c26`: entries `1603` to `1606` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g1 : List ModelSpec := [
  ⟨7, 0, 0, [2, 3, 4, 5, 7, 11, 12], [0, 8, 13, 11, 12, 10, 3]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 7, 11, 12], [0, 1, 4, 6, 7, 11, 12]⟩,
  ⟨7, 0, 0, [0, 2, 4, 6, 7, 11, 12], [0, 1, 4, 6, 10, 12, 11]⟩,
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 11, 12], [0, 3, 2, 7, 6, 13, 14]⟩
]

/-- Group `2` of `modelsShard3_c26`: entries `1607` to `1610` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g2 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 6, 7, 11, 12], [0, 3, 4, 6, 7, 11, 12]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 11, 12], [0, 1, 2, 10, 6, 15, 14]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 7, 11, 12], [0, 4, 3, 6, 10, 12, 11]⟩,
  ⟨7, 0, 0, [1, 4, 5, 6, 7, 11, 12], [0, 13, 8, 2, 9, 3, 10]⟩
]

/-- Group `3` of `modelsShard3_c26`: entries `1611` to `1614` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g3 : List ModelSpec := [
  ⟨7, 0, 0, [2, 4, 5, 6, 7, 11, 12], [0, 13, 11, 2, 12, 10, 3]⟩,
  ⟨7, 0, 0, [0, 1, 4, 5, 8, 11, 12], [0, 1, 4, 5, 8, 11, 12]⟩,
  ⟨7, 0, 0, [0, 2, 4, 5, 8, 11, 12], [0, 1, 4, 3, 9, 12, 11]⟩,
  ⟨7, 0, 0, [1, 2, 4, 5, 8, 11, 12], [0, 6, 13, 8, 5, 3, 10]⟩
]

/-- Group `4` of `modelsShard3_c26`: entries `1615` to `1618` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g4 : List ModelSpec := [
  ⟨7, 0, 0, [0, 3, 4, 5, 8, 11, 12], [0, 3, 2, 1, 10, 13, 14]⟩,
  ⟨7, 0, 0, [0, 3, 4, 5, 8, 11, 12], [0, 3, 4, 5, 8, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 8, 11, 12], [0, 1, 4, 6, 8, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 6, 8, 11, 12], [0, 4, 1, 10, 7, 15, 14]⟩
]

/-- Group `5` of `modelsShard3_c26`: entries `1619` to `1622` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g5 : List ModelSpec := [
  ⟨7, 0, 0, [0, 2, 4, 6, 8, 11, 12], [0, 1, 4, 6, 9, 12, 11]⟩,
  ⟨7, 0, 0, [0, 2, 4, 6, 8, 11, 12], [0, 3, 1, 10, 7, 15, 14]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 8, 11, 12], [0, 1, 2, 10, 7, 15, 14]⟩,
  ⟨7, 0, 0, [0, 4, 5, 6, 8, 11, 12], [0, 4, 3, 6, 9, 12, 11]⟩
]

/-- Group `6` of `modelsShard3_c26`: entries `1623` to `1626` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g6 : List ModelSpec := [
  ⟨7, 0, 0, [1, 4, 5, 6, 8, 11, 12], [0, 13, 8, 2, 5, 3, 10]⟩,
  ⟨7, 0, 0, [2, 4, 5, 6, 8, 11, 12], [0, 13, 11, 2, 7, 10, 3]⟩,
  ⟨7, 0, 0, [0, 4, 5, 7, 8, 11, 12], [0, 1, 2, 6, 7, 15, 14]⟩,
  ⟨7, 0, 0, [0, 4, 5, 7, 8, 11, 12], [0, 4, 3, 10, 9, 12, 11]⟩
]

/-- Group `7` of `modelsShard3_c26`: entries `1627` to `1630` of `enumMode1Models` (`4` models). -/
def modelsShard3_c26_g7 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 4, 7, 9, 11, 12], [0, 1, 4, 7, 9, 11, 12]⟩,
  ⟨7, 0, 0, [0, 2, 4, 7, 9, 11, 12], [0, 1, 4, 10, 8, 12, 11]⟩,
  ⟨7, 0, 0, [1, 2, 4, 7, 9, 11, 12], [0, 6, 13, 9, 7, 3, 10]⟩,
  ⟨7, 0, 0, [0, 3, 4, 7, 9, 11, 12], [0, 3, 4, 7, 9, 11, 12]⟩
]

/-- Chunk `26` of `modelsShard3`: entries `1599` to `1630` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c26_g0 ++ … ++ modelsShard3_c26_g7`.
The theorem `certsShard3_c26_ok` in `Cert3/Part11.lean` checks it with `checkModelList`. -/
def modelsShard3_c26 : List ModelSpec :=
  modelsShard3_c26_g0 ++ modelsShard3_c26_g1 ++ modelsShard3_c26_g2 ++ modelsShard3_c26_g3 ++ modelsShard3_c26_g4 ++ modelsShard3_c26_g5 ++ modelsShard3_c26_g6 ++ modelsShard3_c26_g7

/-- Group `0` of `modelsShard3_c27`: entries `1631` to `1634` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g0 : List ModelSpec := [
  ⟨7, 0, 0, [2, 4, 5, 7, 9, 11, 12], [0, 13, 11, 12, 5, 10, 3]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 9, 11, 12], [0, 4, 6, 7, 9, 11, 12]⟩,
  ⟨7, 0, 0, [1, 4, 6, 7, 9, 11, 12], [0, 13, 2, 9, 7, 3, 10]⟩,
  ⟨7, 0, 0, [2, 4, 6, 7, 9, 11, 12], [0, 13, 2, 12, 5, 10, 3]⟩
]

/-- Group `1` of `modelsShard3_c27`: entries `1635` to `1638` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g1 : List ModelSpec := [
  ⟨7, 0, 0, [0, 1, 4, 8, 9, 11, 12], [0, 1, 4, 8, 9, 11, 12]⟩,
  ⟨7, 0, 0, [1, 2, 4, 8, 9, 11, 12], [0, 6, 13, 5, 7, 3, 10]⟩,
  ⟨7, 0, 0, [0, 3, 4, 8, 9, 11, 12], [0, 3, 4, 8, 9, 11, 12]⟩,
  ⟨7, 0, 0, [0, 4, 6, 8, 9, 11, 12], [0, 4, 6, 8, 9, 11, 12]⟩
]

/-- Group `2` of `modelsShard3_c27`: entries `1639` to `1642` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g2 : List ModelSpec := [
  ⟨7, 0, 0, [1, 4, 6, 8, 9, 11, 12], [0, 13, 2, 5, 7, 3, 10]⟩,
  ⟨7, 0, 0, [3, 4, 6, 8, 9, 11, 12], [0, 7, 10, 1, 13, 15, 2]⟩,
  ⟨7, 0, 0, [4, 6, 7, 8, 9, 11, 12], [0, 14, 3, 8, 9, 11, 12]⟩,
  ⟨7, 0, 0, [0, 1, 4, 7, 10, 11, 12], [0, 1, 4, 7, 10, 11, 12]⟩
]

/-- Group `3` of `modelsShard3_c27`: entries `1643` to `1646` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g3 : List ModelSpec := [
  ⟨7, 0, 0, [1, 2, 4, 7, 10, 11, 12], [0, 6, 13, 9, 12, 3, 10]⟩,
  ⟨7, 0, 0, [0, 4, 6, 7, 10, 11, 12], [0, 4, 6, 7, 10, 11, 12]⟩,
  ⟨7, 0, 0, [1, 4, 6, 7, 10, 11, 12], [0, 13, 2, 9, 12, 3, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]⟩
]

/-- Group `4` of `modelsShard3_c27`: entries `1647` to `1650` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7], [0, 3, 4, 5, 1, 2, 10, 6]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 8]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 2, 3, 4, 5, 7, 8]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7, 8]⟩
]

/-- Group `5` of `modelsShard3_c27`: entries `1651` to `1654` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6, 7, 8]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8], [0, 1, 2, 4, 5, 6, 7, 8]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8], [0, 1, 3, 4, 5, 6, 7, 8]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8], [0, 1, 5, 4, 3, 6, 10, 9]⟩
]

/-- Group `6` of `modelsShard3_c27`: entries `1655` to `1658` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8], [0, 6, 11, 13, 8, 2, 9, 5]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9], [0, 1, 2, 3, 4, 5, 7, 9]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9], [0, 1, 2, 3, 4, 6, 7, 9]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 6, 7, 9], [0, 1, 2, 3, 5, 6, 7, 9]⟩
]

/-- Group `7` of `modelsShard3_c27`: entries `1659` to `1662` of `enumMode1Models` (`4` models). -/
def modelsShard3_c27_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 6, 7, 9], [0, 1, 2, 4, 5, 6, 7, 9]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9], [0, 1, 3, 4, 5, 6, 7, 9]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9], [0, 1, 5, 4, 3, 6, 10, 8]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9], [0, 6, 11, 13, 8, 2, 9, 7]⟩
]

/-- Chunk `27` of `modelsShard3`: entries `1631` to `1662` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c27_g0 ++ … ++ modelsShard3_c27_g7`.
The theorem `certsShard3_c27_ok` in `Cert3/Part11.lean` checks it with `checkModelList`. -/
def modelsShard3_c27 : List ModelSpec :=
  modelsShard3_c27_g0 ++ modelsShard3_c27_g1 ++ modelsShard3_c27_g2 ++ modelsShard3_c27_g3 ++ modelsShard3_c27_g4 ++ modelsShard3_c27_g5 ++ modelsShard3_c27_g6 ++ modelsShard3_c27_g7

/-- Group `0` of `modelsShard3_c28`: entries `1663` to `1666` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9], [0, 1, 2, 3, 4, 5, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9], [0, 1, 2, 3, 4, 6, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 6, 8, 9], [0, 1, 2, 3, 5, 6, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9], [0, 1, 3, 4, 5, 6, 8, 9]⟩
]

/-- Group `1` of `modelsShard3_c28`: entries `1667` to `1670` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g1 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9], [0, 6, 11, 13, 8, 2, 5, 7]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9], [0, 1, 2, 3, 4, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 7, 8, 9], [0, 1, 2, 3, 5, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9], [0, 1, 2, 4, 5, 7, 8, 9]⟩
]

/-- Group `2` of `modelsShard3_c28`: entries `1671` to `1674` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9], [0, 1, 3, 4, 5, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9], [0, 1, 5, 4, 3, 10, 9, 8]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9], [0, 6, 11, 13, 8, 9, 5, 7]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 6, 7, 8, 9], [0, 1, 2, 3, 6, 7, 8, 9]⟩
]

/-- Group `3` of `modelsShard3_c28`: entries `1675` to `1678` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9], [0, 1, 2, 4, 6, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9], [0, 1, 3, 4, 6, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9], [0, 1, 5, 4, 6, 10, 9, 8]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9], [0, 6, 11, 13, 2, 9, 5, 7]⟩
]

/-- Group `4` of `modelsShard3_c28`: entries `1679` to `1682` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 5, 6, 7, 8, 9], [0, 1, 2, 5, 6, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 6, 7, 8, 9], [0, 1, 3, 5, 6, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 2, 3, 5, 6, 7, 8, 9], [0, 1, 5, 3, 6, 10, 9, 8]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 6, 7, 8, 9], [0, 6, 11, 8, 2, 9, 5, 7]⟩
]

/-- Group `5` of `modelsShard3_c28`: entries `1683` to `1686` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9], [0, 1, 4, 5, 6, 7, 8, 9]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9], [0, 1, 4, 3, 6, 10, 9, 8]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 7, 8, 9], [0, 6, 13, 8, 2, 9, 5, 7]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9], [0, 3, 4, 5, 6, 7, 8, 9]⟩
]

/-- Group `6` of `modelsShard3_c28`: entries `1687` to `1690` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9], [0, 11, 13, 8, 2, 9, 5, 7]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9], [0, 8, 13, 11, 2, 12, 7, 5]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10], [0, 1, 2, 3, 4, 5, 7, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 7, 10], [0, 1, 2, 3, 4, 6, 7, 10]⟩
]

/-- Group `7` of `modelsShard3_c28`: entries `1691` to `1694` of `enumMode1Models` (`4` models). -/
def modelsShard3_c28_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 6, 7, 10], [0, 1, 2, 3, 5, 6, 7, 10]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10], [0, 1, 3, 4, 5, 6, 7, 10]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10], [0, 6, 11, 13, 8, 2, 9, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 7, 8, 10], [0, 1, 2, 3, 4, 7, 8, 10]⟩
]

/-- Chunk `28` of `modelsShard3`: entries `1663` to `1694` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c28_g0 ++ … ++ modelsShard3_c28_g7`.
The theorem `certsShard3_c28_ok` in `Cert3/Part12.lean` checks it with `checkModelList`. -/
def modelsShard3_c28 : List ModelSpec :=
  modelsShard3_c28_g0 ++ modelsShard3_c28_g1 ++ modelsShard3_c28_g2 ++ modelsShard3_c28_g3 ++ modelsShard3_c28_g4 ++ modelsShard3_c28_g5 ++ modelsShard3_c28_g6 ++ modelsShard3_c28_g7

/-- Group `0` of `modelsShard3_c29`: entries `1695` to `1698` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 7, 8, 10], [0, 1, 2, 3, 5, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 7, 8, 10], [0, 1, 2, 4, 5, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 8, 10], [0, 1, 3, 4, 5, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10], [0, 1, 5, 4, 3, 10, 9, 7]⟩
]

/-- Group `1` of `modelsShard3_c29`: entries `1699` to `1702` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g1 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10], [0, 6, 11, 13, 8, 9, 5, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 6, 7, 8, 10], [0, 1, 2, 3, 6, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 7, 8, 10], [0, 1, 2, 4, 6, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 7, 8, 10], [0, 1, 3, 4, 6, 7, 8, 10]⟩
]

/-- Group `2` of `modelsShard3_c29`: entries `1703` to `1706` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 7, 8, 10], [0, 1, 5, 4, 6, 10, 9, 7]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 7, 8, 10], [0, 6, 11, 13, 2, 9, 5, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 5, 6, 7, 8, 10], [0, 1, 2, 5, 6, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 6, 7, 8, 10], [0, 1, 3, 5, 6, 7, 8, 10]⟩
]

/-- Group `3` of `modelsShard3_c29`: entries `1707` to `1710` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 5, 6, 7, 8, 10], [0, 1, 5, 3, 6, 10, 9, 7]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 6, 7, 8, 10], [0, 6, 11, 8, 2, 9, 5, 12]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 7, 8, 10], [0, 1, 4, 5, 6, 7, 8, 10]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 7, 8, 10], [0, 1, 4, 3, 6, 10, 9, 7]⟩
]

/-- Group `4` of `modelsShard3_c29`: entries `1711` to `1714` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g4 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 7, 8, 10], [0, 6, 13, 8, 2, 9, 5, 12]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10], [0, 3, 4, 5, 6, 7, 8, 10]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 8, 10], [0, 11, 13, 8, 2, 9, 5, 12]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 8, 10], [0, 8, 13, 11, 2, 12, 7, 9]⟩
]

/-- Group `5` of `modelsShard3_c29`: entries `1715` to `1718` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 7, 8, 9, 10], [0, 1, 2, 3, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 7, 8, 9, 10], [0, 1, 2, 4, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 8, 9, 10], [0, 1, 3, 4, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 8, 9, 10], [0, 1, 5, 4, 10, 9, 8, 7]⟩
]

/-- Group `6` of `modelsShard3_c29`: entries `1719` to `1722` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 8, 9, 10], [0, 6, 11, 13, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 7, 8, 9, 10], [0, 1, 3, 5, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 7, 8, 9, 10], [0, 6, 11, 8, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 8, 9, 10], [0, 3, 4, 5, 7, 8, 9, 10]⟩
]

/-- Group `7` of `modelsShard3_c29`: entries `1723` to `1726` of `enumMode1Models` (`4` models). -/
def modelsShard3_c29_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 4, 5, 7, 8, 9, 10], [0, 11, 13, 8, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 6, 7, 8, 9, 10], [0, 1, 2, 6, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [0, 1, 3, 6, 7, 8, 9, 10], [0, 1, 3, 6, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [0, 2, 3, 6, 7, 8, 9, 10], [0, 1, 5, 6, 10, 9, 8, 7]⟩
]

/-- Chunk `29` of `modelsShard3`: entries `1695` to `1726` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c29_g0 ++ … ++ modelsShard3_c29_g7`.
The theorem `certsShard3_c29_ok` in `Cert3/Part12.lean` checks it with `checkModelList`. -/
def modelsShard3_c29 : List ModelSpec :=
  modelsShard3_c29_g0 ++ modelsShard3_c29_g1 ++ modelsShard3_c29_g2 ++ modelsShard3_c29_g3 ++ modelsShard3_c29_g4 ++ modelsShard3_c29_g5 ++ modelsShard3_c29_g6 ++ modelsShard3_c29_g7

/-- Group `0` of `modelsShard3_c30`: entries `1727` to `1730` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g0 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 6, 7, 8, 9, 10], [0, 6, 11, 2, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 7, 8, 9, 10], [0, 1, 4, 6, 7, 8, 9, 10]⟩,
  ⟨8, 0, 0, [1, 2, 4, 6, 7, 8, 9, 10], [0, 6, 13, 2, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10], [0, 3, 4, 6, 7, 8, 9, 10]⟩
]

/-- Group `1` of `modelsShard3_c30`: entries `1731` to `1734` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10], [0, 4, 3, 9, 8, 7, 6, 10]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 8, 9, 10], [0, 11, 13, 2, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 8, 9, 10], [0, 8, 13, 2, 12, 7, 5, 9]⟩,
  ⟨8, 0, 0, [0, 3, 5, 6, 7, 8, 9, 10], [0, 3, 5, 6, 7, 8, 9, 10]⟩
]

/-- Group `2` of `modelsShard3_c30`: entries `1735` to `1738` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g2 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 5, 6, 7, 8, 9, 10], [0, 11, 8, 2, 9, 5, 7, 12]⟩,
  ⟨8, 0, 0, [3, 4, 5, 6, 7, 8, 9, 10], [0, 7, 14, 10, 6, 1, 13, 4]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 6, 11], [0, 1, 2, 3, 4, 5, 6, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 7, 11], [0, 1, 2, 3, 4, 5, 7, 11]⟩
]

/-- Group `3` of `modelsShard3_c30`: entries `1739` to `1742` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 7, 11], [0, 1, 2, 3, 4, 6, 7, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 6, 7, 11], [0, 1, 2, 4, 5, 6, 7, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 7, 11], [0, 1, 3, 4, 5, 6, 7, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 6, 7, 11], [0, 1, 5, 4, 3, 6, 10, 12]⟩
]

/-- Group `4` of `modelsShard3_c30`: entries `1743` to `1746` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g4 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 7, 11], [0, 6, 11, 13, 8, 2, 9, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 8, 11], [0, 1, 2, 3, 4, 5, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 8, 11], [0, 1, 2, 3, 4, 6, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 6, 8, 11], [0, 1, 2, 3, 5, 6, 8, 11]⟩
]

/-- Group `5` of `modelsShard3_c30`: entries `1747` to `1750` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 6, 8, 11], [0, 1, 2, 4, 5, 6, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 8, 11], [0, 1, 3, 4, 5, 6, 8, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 6, 8, 11], [0, 1, 5, 4, 3, 6, 9, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 8, 11], [0, 6, 11, 13, 8, 2, 5, 3]⟩
]

/-- Group `6` of `modelsShard3_c30`: entries `1751` to `1754` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g6 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 7, 8, 11], [0, 1, 2, 3, 4, 7, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 7, 8, 11], [0, 1, 2, 3, 5, 7, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 7, 8, 11], [0, 1, 2, 4, 5, 7, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 8, 11], [0, 1, 3, 4, 5, 7, 8, 11]⟩
]

/-- Group `7` of `modelsShard3_c30`: entries `1755` to `1758` of `enumMode1Models` (`4` models). -/
def modelsShard3_c30_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 8, 11], [0, 1, 5, 4, 3, 10, 9, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 8, 11], [0, 6, 11, 13, 8, 9, 5, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 6, 7, 8, 11], [0, 1, 2, 3, 6, 7, 8, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 7, 8, 11], [0, 1, 2, 4, 6, 7, 8, 11]⟩
]

/-- Chunk `30` of `modelsShard3`: entries `1727` to `1758` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c30_g0 ++ … ++ modelsShard3_c30_g7`.
The theorem `certsShard3_c30_ok` in `Cert3/Part13.lean` checks it with `checkModelList`. -/
def modelsShard3_c30 : List ModelSpec :=
  modelsShard3_c30_g0 ++ modelsShard3_c30_g1 ++ modelsShard3_c30_g2 ++ modelsShard3_c30_g3 ++ modelsShard3_c30_g4 ++ modelsShard3_c30_g5 ++ modelsShard3_c30_g6 ++ modelsShard3_c30_g7

/-- Group `0` of `modelsShard3_c31`: entries `1759` to `1762` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 7, 8, 11], [0, 1, 3, 4, 6, 7, 8, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 7, 8, 11], [0, 1, 5, 4, 6, 10, 9, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 7, 8, 11], [0, 6, 11, 13, 2, 9, 5, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 6, 7, 8, 11], [0, 1, 3, 5, 6, 7, 8, 11]⟩
]

/-- Group `1` of `modelsShard3_c31`: entries `1763` to `1766` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 5, 6, 7, 8, 11], [0, 1, 5, 3, 6, 10, 9, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 6, 7, 8, 11], [0, 6, 11, 8, 2, 9, 5, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 7, 8, 11], [0, 1, 4, 5, 6, 7, 8, 11]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 7, 8, 11], [0, 1, 4, 3, 6, 10, 9, 12]⟩
]

/-- Group `2` of `modelsShard3_c31`: entries `1767` to `1770` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g2 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 7, 8, 11], [0, 6, 13, 8, 2, 9, 5, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 8, 11], [0, 3, 2, 1, 7, 6, 10, 13]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 8, 11], [0, 3, 4, 5, 6, 7, 8, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 8, 11], [0, 11, 13, 8, 2, 9, 5, 3]⟩
]

/-- Group `3` of `modelsShard3_c31`: entries `1771` to `1774` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g3 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 8, 11], [0, 8, 13, 11, 2, 12, 7, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 9, 11], [0, 1, 2, 3, 4, 5, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 9, 11], [0, 1, 2, 3, 4, 6, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 6, 9, 11], [0, 1, 2, 4, 5, 6, 9, 11]⟩
]

/-- Group `4` of `modelsShard3_c31`: entries `1775` to `1778` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 9, 11], [0, 1, 3, 4, 5, 6, 9, 11]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 9, 11], [0, 6, 11, 13, 8, 2, 7, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 7, 9, 11], [0, 1, 2, 3, 4, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 7, 9, 11], [0, 1, 2, 3, 5, 7, 9, 11]⟩
]

/-- Group `5` of `modelsShard3_c31`: entries `1779` to `1782` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 7, 9, 11], [0, 1, 2, 4, 5, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 9, 11], [0, 1, 3, 4, 5, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 9, 11], [0, 1, 5, 4, 3, 10, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 9, 11], [0, 6, 11, 13, 8, 9, 7, 3]⟩
]

/-- Group `6` of `modelsShard3_c31`: entries `1783` to `1786` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g6 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 6, 7, 9, 11], [0, 1, 2, 3, 6, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 7, 9, 11], [0, 1, 2, 4, 6, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 7, 9, 11], [0, 1, 3, 4, 6, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 7, 9, 11], [0, 1, 5, 4, 6, 10, 8, 12]⟩
]

/-- Group `7` of `modelsShard3_c31`: entries `1787` to `1790` of `enumMode1Models` (`4` models). -/
def modelsShard3_c31_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 7, 9, 11], [0, 6, 11, 13, 2, 9, 7, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 6, 7, 9, 11], [0, 1, 3, 5, 6, 7, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 5, 6, 7, 9, 11], [0, 1, 5, 3, 6, 10, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 6, 7, 9, 11], [0, 6, 11, 8, 2, 9, 7, 3]⟩
]

/-- Chunk `31` of `modelsShard3`: entries `1759` to `1790` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c31_g0 ++ … ++ modelsShard3_c31_g7`.
The theorem `certsShard3_c31_ok` in `Cert3/Part13.lean` checks it with `checkModelList`. -/
def modelsShard3_c31 : List ModelSpec :=
  modelsShard3_c31_g0 ++ modelsShard3_c31_g1 ++ modelsShard3_c31_g2 ++ modelsShard3_c31_g3 ++ modelsShard3_c31_g4 ++ modelsShard3_c31_g5 ++ modelsShard3_c31_g6 ++ modelsShard3_c31_g7

/-- Group `0` of `modelsShard3_c32`: entries `1791` to `1794` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 7, 9, 11], [0, 1, 4, 3, 6, 10, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 7, 9, 11], [0, 6, 13, 8, 2, 9, 7, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 9, 11], [0, 3, 4, 5, 6, 7, 9, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 9, 11], [0, 11, 13, 8, 2, 9, 7, 3]⟩
]

/-- Group `1` of `modelsShard3_c32`: entries `1795` to `1798` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g1 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 9, 11], [0, 8, 13, 11, 2, 12, 5, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 8, 9, 11], [0, 1, 2, 3, 4, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 8, 9, 11], [0, 1, 3, 4, 5, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 8, 9, 11], [0, 1, 5, 4, 3, 9, 8, 12]⟩
]

/-- Group `2` of `modelsShard3_c32`: entries `1799` to `1802` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g2 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 8, 9, 11], [0, 6, 11, 13, 8, 5, 7, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 8, 9, 11], [0, 1, 2, 4, 6, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 8, 9, 11], [0, 1, 3, 4, 6, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 8, 9, 11], [0, 1, 5, 4, 6, 9, 8, 12]⟩
]

/-- Group `3` of `modelsShard3_c32`: entries `1803` to `1806` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g3 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 8, 9, 11], [0, 6, 11, 13, 2, 5, 7, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 8, 9, 11], [0, 1, 4, 5, 6, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 8, 9, 11], [0, 1, 4, 3, 6, 9, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 8, 9, 11], [0, 6, 13, 8, 2, 5, 7, 3]⟩
]

/-- Group `4` of `modelsShard3_c32`: entries `1807` to `1810` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 8, 9, 11], [0, 3, 4, 5, 6, 8, 9, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 8, 9, 11], [0, 11, 13, 8, 2, 5, 7, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 8, 9, 11], [0, 8, 13, 11, 2, 7, 5, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 7, 8, 9, 11], [0, 1, 2, 4, 7, 8, 9, 11]⟩
]

/-- Group `5` of `modelsShard3_c32`: entries `1811` to `1814` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 8, 9, 11], [0, 1, 3, 4, 7, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 8, 9, 11], [0, 1, 5, 4, 10, 9, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 8, 9, 11], [0, 6, 11, 13, 9, 5, 7, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 7, 8, 9, 11], [0, 1, 3, 5, 7, 8, 9, 11]⟩
]

/-- Group `6` of `modelsShard3_c32`: entries `1815` to `1818` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g6 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 5, 7, 8, 9, 11], [0, 1, 5, 3, 10, 9, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 7, 8, 9, 11], [0, 6, 11, 8, 9, 5, 7, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 7, 8, 9, 11], [0, 1, 4, 5, 7, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 7, 8, 9, 11], [0, 1, 4, 3, 10, 9, 8, 12]⟩
]

/-- Group `7` of `modelsShard3_c32`: entries `1819` to `1822` of `enumMode1Models` (`4` models). -/
def modelsShard3_c32_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 5, 7, 8, 9, 11], [0, 6, 13, 8, 9, 5, 7, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 8, 9, 11], [0, 1, 5, 4, 7, 6, 10, 15]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 8, 9, 11], [0, 3, 4, 5, 7, 8, 9, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 7, 8, 9, 11], [0, 11, 13, 8, 9, 5, 7, 3]⟩
]

/-- Chunk `32` of `modelsShard3`: entries `1791` to `1822` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c32_g0 ++ … ++ modelsShard3_c32_g7`.
The theorem `certsShard3_c32_ok` in `Cert3/Part14.lean` checks it with `checkModelList`. -/
def modelsShard3_c32 : List ModelSpec :=
  modelsShard3_c32_g0 ++ modelsShard3_c32_g1 ++ modelsShard3_c32_g2 ++ modelsShard3_c32_g3 ++ modelsShard3_c32_g4 ++ modelsShard3_c32_g5 ++ modelsShard3_c32_g6 ++ modelsShard3_c32_g7

/-- Group `0` of `modelsShard3_c33`: entries `1823` to `1826` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g0 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 7, 8, 9, 11], [0, 8, 13, 11, 12, 7, 5, 10]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 7, 8, 9, 11], [0, 1, 4, 6, 7, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 2, 4, 6, 7, 8, 9, 11], [0, 1, 4, 6, 10, 9, 8, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 6, 7, 8, 9, 11], [0, 6, 13, 2, 9, 5, 7, 3]⟩
]

/-- Group `1` of `modelsShard3_c33`: entries `1827` to `1830` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 8, 9, 11], [0, 3, 4, 6, 7, 8, 9, 11]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 8, 9, 11], [0, 4, 3, 9, 8, 7, 6, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 8, 9, 11], [0, 11, 13, 2, 9, 5, 7, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 8, 9, 11], [0, 8, 13, 2, 12, 7, 5, 10]⟩
]

/-- Group `2` of `modelsShard3_c33`: entries `1831` to `1834` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g2 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 5, 6, 7, 8, 9, 11], [0, 8, 11, 2, 12, 7, 5, 10]⟩,
  ⟨8, 0, 0, [0, 4, 5, 6, 7, 8, 9, 11], [0, 4, 3, 6, 10, 9, 8, 12]⟩,
  ⟨8, 0, 0, [1, 4, 5, 6, 7, 8, 9, 11], [0, 13, 8, 2, 9, 5, 7, 3]⟩,
  ⟨8, 0, 0, [2, 4, 5, 6, 7, 8, 9, 11], [0, 13, 11, 2, 12, 7, 5, 10]⟩
]

/-- Group `3` of `modelsShard3_c33`: entries `1835` to `1838` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g3 : List ModelSpec := [
  ⟨8, 0, 0, [3, 4, 5, 6, 7, 8, 9, 11], [0, 7, 14, 10, 6, 1, 13, 15]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 10, 11], [0, 1, 2, 3, 4, 5, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 10, 11], [0, 1, 2, 3, 4, 6, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 6, 10, 11], [0, 1, 2, 4, 5, 6, 10, 11]⟩
]

/-- Group `4` of `modelsShard3_c33`: entries `1839` to `1842` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 10, 11], [0, 1, 3, 4, 5, 6, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 7, 10, 11], [0, 1, 2, 3, 4, 7, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 10, 11], [0, 1, 3, 4, 5, 7, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 10, 11], [0, 1, 5, 4, 3, 10, 7, 12]⟩
]

/-- Group `5` of `modelsShard3_c33`: entries `1843` to `1846` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g5 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 10, 11], [0, 6, 11, 13, 8, 9, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 7, 10, 11], [0, 1, 2, 4, 6, 7, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 7, 10, 11], [0, 1, 3, 4, 6, 7, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 7, 10, 11], [0, 1, 5, 4, 6, 10, 7, 12]⟩
]

/-- Group `6` of `modelsShard3_c33`: entries `1847` to `1850` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 7, 10, 11], [0, 6, 11, 13, 2, 9, 12, 3]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 7, 10, 11], [0, 1, 4, 3, 6, 10, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 7, 10, 11], [0, 6, 13, 8, 2, 9, 12, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 10, 11], [0, 3, 4, 5, 6, 7, 10, 11]⟩
]

/-- Group `7` of `modelsShard3_c33`: entries `1851` to `1854` of `enumMode1Models` (`4` models). -/
def modelsShard3_c33_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 10, 11], [0, 11, 13, 8, 2, 9, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 10, 11], [0, 8, 13, 11, 2, 12, 9, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 8, 10, 11], [0, 1, 2, 3, 4, 8, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 8, 10, 11], [0, 1, 2, 3, 5, 8, 10, 11]⟩
]

/-- Chunk `33` of `modelsShard3`: entries `1823` to `1854` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c33_g0 ++ … ++ modelsShard3_c33_g7`.
The theorem `certsShard3_c33_ok` in `Cert3/Part14.lean` checks it with `checkModelList`. -/
def modelsShard3_c33 : List ModelSpec :=
  modelsShard3_c33_g0 ++ modelsShard3_c33_g1 ++ modelsShard3_c33_g2 ++ modelsShard3_c33_g3 ++ modelsShard3_c33_g4 ++ modelsShard3_c33_g5 ++ modelsShard3_c33_g6 ++ modelsShard3_c33_g7

/-- Group `0` of `modelsShard3_c34`: entries `1855` to `1858` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 8, 10, 11], [0, 1, 3, 4, 5, 8, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 8, 10, 11], [0, 1, 5, 4, 3, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 8, 10, 11], [0, 6, 11, 13, 8, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 8, 10, 11], [0, 1, 2, 4, 6, 8, 10, 11]⟩
]

/-- Group `1` of `modelsShard3_c34`: entries `1859` to `1862` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 8, 10, 11], [0, 1, 3, 4, 6, 8, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 8, 10, 11], [0, 1, 5, 4, 6, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 6, 8, 10, 11], [0, 6, 11, 13, 2, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 6, 8, 10, 11], [0, 1, 3, 5, 6, 8, 10, 11]⟩
]

/-- Group `2` of `modelsShard3_c34`: entries `1863` to `1866` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 5, 6, 8, 10, 11], [0, 1, 5, 3, 6, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 6, 8, 10, 11], [0, 6, 11, 8, 2, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 8, 10, 11], [0, 1, 4, 5, 6, 8, 10, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 8, 10, 11], [0, 6, 13, 8, 2, 5, 12, 3]⟩
]

/-- Group `3` of `modelsShard3_c34`: entries `1867` to `1870` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 8, 10, 11], [0, 3, 4, 5, 6, 8, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 8, 10, 11], [0, 11, 13, 8, 2, 5, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 8, 10, 11], [0, 8, 13, 11, 2, 7, 9, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 7, 8, 10, 11], [0, 1, 2, 4, 7, 8, 10, 11]⟩
]

/-- Group `4` of `modelsShard3_c34`: entries `1871` to `1874` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 8, 10, 11], [0, 1, 3, 4, 7, 8, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 8, 10, 11], [0, 1, 5, 4, 10, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 8, 10, 11], [0, 6, 11, 13, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 7, 8, 10, 11], [0, 1, 3, 5, 7, 8, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c34`: entries `1875` to `1878` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 5, 7, 8, 10, 11], [0, 1, 5, 3, 10, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 7, 8, 10, 11], [0, 6, 11, 8, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 7, 8, 10, 11], [0, 1, 4, 5, 7, 8, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 7, 8, 10, 11], [0, 1, 4, 3, 10, 9, 7, 12]⟩
]

/-- Group `6` of `modelsShard3_c34`: entries `1879` to `1882` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 5, 7, 8, 10, 11], [0, 6, 13, 8, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 8, 10, 11], [0, 3, 4, 5, 7, 8, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 7, 8, 10, 11], [0, 11, 13, 8, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 7, 8, 10, 11], [0, 8, 13, 11, 12, 7, 9, 10]⟩
]

/-- Group `7` of `modelsShard3_c34`: entries `1883` to `1886` of `enumMode1Models` (`4` models). -/
def modelsShard3_c34_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 4, 6, 7, 8, 10, 11], [0, 1, 4, 6, 7, 8, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 4, 6, 7, 8, 10, 11], [0, 1, 4, 6, 10, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 6, 7, 8, 10, 11], [0, 6, 13, 2, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 8, 10, 11], [0, 3, 4, 6, 7, 8, 10, 11]⟩
]

/-- Chunk `34` of `modelsShard3`: entries `1855` to `1886` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c34_g0 ++ … ++ modelsShard3_c34_g7`.
The theorem `certsShard3_c34_ok` in `Cert3/Part15.lean` checks it with `checkModelList`. -/
def modelsShard3_c34 : List ModelSpec :=
  modelsShard3_c34_g0 ++ modelsShard3_c34_g1 ++ modelsShard3_c34_g2 ++ modelsShard3_c34_g3 ++ modelsShard3_c34_g4 ++ modelsShard3_c34_g5 ++ modelsShard3_c34_g6 ++ modelsShard3_c34_g7

/-- Group `0` of `modelsShard3_c35`: entries `1887` to `1890` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 8, 10, 11], [0, 4, 3, 9, 8, 7, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 8, 10, 11], [0, 11, 13, 2, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 8, 10, 11], [0, 8, 13, 2, 12, 7, 9, 10]⟩,
  ⟨8, 0, 0, [0, 3, 5, 6, 7, 8, 10, 11], [0, 3, 5, 6, 7, 8, 10, 11]⟩
]

/-- Group `1` of `modelsShard3_c35`: entries `1891` to `1894` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 4, 5, 6, 7, 8, 10, 11], [0, 4, 3, 6, 10, 9, 7, 12]⟩,
  ⟨8, 0, 0, [1, 4, 5, 6, 7, 8, 10, 11], [0, 13, 8, 2, 9, 5, 12, 3]⟩,
  ⟨8, 0, 0, [2, 4, 5, 6, 7, 8, 10, 11], [0, 13, 11, 2, 12, 7, 9, 10]⟩,
  ⟨8, 0, 0, [3, 4, 5, 6, 7, 8, 10, 11], [0, 7, 14, 10, 6, 1, 4, 15]⟩
]

/-- Group `2` of `modelsShard3_c35`: entries `1895` to `1898` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 9, 10, 11], [0, 1, 2, 3, 4, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 5, 9, 10, 11], [0, 1, 2, 3, 5, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 5, 6, 9, 10, 11], [0, 1, 2, 5, 6, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 9, 10, 11], [0, 1, 3, 4, 7, 9, 10, 11]⟩
]

/-- Group `3` of `modelsShard3_c35`: entries `1899` to `1902` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 9, 10, 11], [0, 1, 5, 4, 10, 8, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 9, 10, 11], [0, 6, 11, 13, 9, 7, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 7, 9, 10, 11], [0, 1, 3, 5, 7, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 5, 7, 9, 10, 11], [0, 1, 5, 3, 10, 8, 7, 12]⟩
]

/-- Group `4` of `modelsShard3_c35`: entries `1903` to `1906` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g4 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 5, 7, 9, 10, 11], [0, 6, 11, 8, 9, 7, 12, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 9, 10, 11], [0, 3, 4, 5, 7, 9, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 7, 9, 10, 11], [0, 11, 13, 8, 9, 7, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 7, 9, 10, 11], [0, 8, 13, 11, 12, 5, 9, 10]⟩
]

/-- Group `5` of `modelsShard3_c35`: entries `1907` to `1910` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g5 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 6, 7, 9, 10, 11], [0, 6, 13, 2, 9, 7, 12, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 9, 10, 11], [0, 3, 4, 6, 7, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 9, 10, 11], [0, 4, 3, 9, 8, 6, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 9, 10, 11], [0, 11, 13, 2, 9, 7, 12, 3]⟩
]

/-- Group `6` of `modelsShard3_c35`: entries `1911` to `1914` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g6 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 9, 10, 11], [0, 8, 13, 2, 12, 5, 9, 10]⟩,
  ⟨8, 0, 0, [0, 3, 5, 6, 7, 9, 10, 11], [0, 3, 5, 6, 7, 9, 10, 11]⟩,
  ⟨8, 0, 0, [3, 4, 5, 6, 7, 9, 10, 11], [0, 7, 14, 10, 6, 13, 4, 15]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 8, 9, 10, 11], [0, 1, 3, 4, 8, 9, 10, 11]⟩
]

/-- Group `7` of `modelsShard3_c35`: entries `1915` to `1918` of `enumMode1Models` (`4` models). -/
def modelsShard3_c35_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 8, 9, 10, 11], [0, 1, 5, 4, 9, 8, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 8, 9, 10, 11], [0, 6, 11, 13, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [0, 1, 3, 5, 8, 9, 10, 11], [0, 1, 3, 5, 8, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 2, 3, 5, 8, 9, 10, 11], [0, 1, 5, 3, 9, 8, 7, 12]⟩
]

/-- Chunk `35` of `modelsShard3`: entries `1887` to `1918` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c35_g0 ++ … ++ modelsShard3_c35_g7`.
The theorem `certsShard3_c35_ok` in `Cert3/Part15.lean` checks it with `checkModelList`. -/
def modelsShard3_c35 : List ModelSpec :=
  modelsShard3_c35_g0 ++ modelsShard3_c35_g1 ++ modelsShard3_c35_g2 ++ modelsShard3_c35_g3 ++ modelsShard3_c35_g4 ++ modelsShard3_c35_g5 ++ modelsShard3_c35_g6 ++ modelsShard3_c35_g7

/-- Group `0` of `modelsShard3_c36`: entries `1919` to `1922` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g0 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 5, 8, 9, 10, 11], [0, 6, 11, 8, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [1, 2, 3, 5, 8, 9, 10, 11], [0, 7, 13, 10, 1, 6, 14, 3]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 8, 9, 10, 11], [0, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 8, 9, 10, 11], [0, 11, 13, 8, 5, 7, 12, 3]⟩
]

/-- Group `1` of `modelsShard3_c36`: entries `1923` to `1926` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g1 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 8, 9, 10, 11], [0, 8, 13, 11, 7, 5, 9, 10]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 8, 9, 10, 11], [0, 1, 4, 6, 8, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 8, 9, 10, 11], [0, 3, 4, 6, 8, 9, 10, 11]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 8, 9, 10, 11], [0, 4, 3, 9, 7, 6, 10, 11]⟩
]

/-- Group `2` of `modelsShard3_c36`: entries `1927` to `1930` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g2 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 4, 6, 8, 9, 10, 11], [0, 11, 13, 2, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 8, 9, 10, 11], [0, 8, 13, 2, 7, 5, 9, 10]⟩,
  ⟨8, 0, 0, [0, 3, 5, 6, 8, 9, 10, 11], [0, 3, 5, 6, 8, 9, 10, 11]⟩,
  ⟨8, 0, 0, [1, 3, 5, 6, 8, 9, 10, 11], [0, 11, 8, 2, 5, 7, 12, 3]⟩
]

/-- Group `3` of `modelsShard3_c36`: entries `1931` to `1934` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g3 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 5, 6, 8, 9, 10, 11], [0, 8, 11, 2, 7, 5, 9, 10]⟩,
  ⟨8, 0, 0, [3, 4, 5, 6, 8, 9, 10, 11], [0, 7, 14, 10, 1, 13, 4, 15]⟩,
  ⟨8, 0, 0, [3, 4, 5, 6, 8, 9, 10, 11], [0, 8, 12, 6, 4, 13, 1, 11]⟩,
  ⟨8, 0, 0, [0, 1, 3, 7, 8, 9, 10, 11], [0, 1, 3, 7, 8, 9, 10, 11]⟩
]

/-- Group `4` of `modelsShard3_c36`: entries `1935` to `1938` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 7, 8, 9, 10, 11], [0, 1, 5, 10, 9, 8, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 3, 7, 8, 9, 10, 11], [0, 6, 11, 9, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [1, 2, 3, 7, 8, 9, 10, 11], [0, 8, 12, 6, 2, 9, 13, 4]⟩,
  ⟨8, 0, 0, [0, 1, 4, 7, 8, 9, 10, 11], [0, 1, 4, 7, 8, 9, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c36`: entries `1939` to `1942` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 4, 7, 8, 9, 10, 11], [0, 1, 4, 10, 9, 8, 7, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 7, 8, 9, 10, 11], [0, 6, 13, 9, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [1, 3, 4, 7, 8, 9, 10, 11], [0, 11, 13, 9, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [0, 3, 5, 7, 8, 9, 10, 11], [0, 3, 5, 7, 8, 9, 10, 11]⟩
]

/-- Group `6` of `modelsShard3_c36`: entries `1943` to `1946` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 5, 7, 8, 9, 10, 11], [0, 11, 8, 9, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [2, 3, 5, 7, 8, 9, 10, 11], [0, 8, 11, 12, 7, 5, 9, 10]⟩,
  ⟨8, 0, 0, [1, 4, 5, 7, 8, 9, 10, 11], [0, 13, 8, 9, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [2, 4, 5, 7, 8, 9, 10, 11], [0, 13, 11, 12, 7, 5, 9, 10]⟩
]

/-- Group `7` of `modelsShard3_c36`: entries `1947` to `1950` of `enumMode1Models` (`4` models). -/
def modelsShard3_c36_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 6, 7, 8, 9, 10, 11], [0, 11, 2, 9, 5, 7, 12, 3]⟩,
  ⟨8, 0, 0, [0, 4, 6, 7, 8, 9, 10, 11], [0, 3, 9, 8, 7, 6, 10, 11]⟩,
  ⟨8, 0, 0, [0, 4, 6, 7, 8, 9, 10, 11], [0, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨8, 0, 0, [1, 4, 6, 7, 8, 9, 10, 11], [0, 13, 2, 9, 5, 7, 12, 3]⟩
]

/-- Chunk `36` of `modelsShard3`: entries `1919` to `1950` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c36_g0 ++ … ++ modelsShard3_c36_g7`.
The theorem `certsShard3_c36_ok` in `Cert3/Part16.lean` checks it with `checkModelList`. -/
def modelsShard3_c36 : List ModelSpec :=
  modelsShard3_c36_g0 ++ modelsShard3_c36_g1 ++ modelsShard3_c36_g2 ++ modelsShard3_c36_g3 ++ modelsShard3_c36_g4 ++ modelsShard3_c36_g5 ++ modelsShard3_c36_g6 ++ modelsShard3_c36_g7

/-- Group `0` of `modelsShard3_c37`: entries `1951` to `1954` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g0 : List ModelSpec := [
  ⟨8, 0, 0, [2, 4, 6, 7, 8, 9, 10, 11], [0, 13, 2, 12, 7, 5, 9, 10]⟩,
  ⟨8, 0, 0, [3, 4, 6, 7, 8, 9, 10, 11], [0, 7, 9, 8, 3, 14, 5, 11]⟩,
  ⟨8, 0, 0, [3, 4, 6, 7, 8, 9, 10, 11], [0, 7, 10, 6, 1, 13, 4, 15]⟩,
  ⟨8, 0, 0, [3, 5, 6, 7, 8, 9, 10, 11], [0, 14, 7, 6, 2, 15, 4, 13]⟩
]

/-- Group `1` of `modelsShard3_c37`: entries `1955` to `1958` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g1 : List ModelSpec := [
  ⟨8, 0, 0, [4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 14, 5, 9, 8, 3, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 5, 11, 12], [0, 1, 2, 3, 4, 5, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 6, 11, 12], [0, 1, 2, 3, 4, 6, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 6, 11, 12], [0, 1, 3, 4, 5, 6, 11, 12]⟩
]

/-- Group `2` of `modelsShard3_c37`: entries `1959` to `1962` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g2 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 6, 11, 12], [0, 6, 11, 13, 8, 2, 3, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 3, 4, 7, 11, 12], [0, 1, 2, 3, 4, 7, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 7, 11, 12], [0, 1, 2, 4, 5, 7, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 11, 12], [0, 1, 3, 4, 5, 7, 11, 12]⟩
]

/-- Group `3` of `modelsShard3_c37`: entries `1963` to `1966` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 11, 12], [0, 1, 5, 4, 3, 10, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 11, 12], [0, 6, 11, 13, 8, 9, 3, 10]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 7, 11, 12], [0, 1, 2, 4, 6, 7, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 7, 11, 12], [0, 1, 3, 4, 6, 7, 11, 12]⟩
]

/-- Group `4` of `modelsShard3_c37`: entries `1967` to `1970` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 7, 11, 12], [0, 1, 5, 4, 6, 10, 12, 11]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 7, 11, 12], [0, 1, 4, 5, 6, 7, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 7, 11, 12], [0, 1, 4, 3, 6, 10, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 7, 11, 12], [0, 6, 13, 8, 2, 9, 3, 10]⟩
]

/-- Group `5` of `modelsShard3_c37`: entries `1971` to `1974` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 11, 12], [0, 3, 2, 1, 7, 6, 13, 14]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 11, 12], [0, 3, 4, 5, 6, 7, 11, 12]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 11, 12], [0, 11, 13, 8, 2, 9, 3, 10]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 11, 12], [0, 8, 13, 11, 2, 12, 10, 3]⟩
]

/-- Group `6` of `modelsShard3_c37`: entries `1975` to `1978` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g6 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 5, 8, 11, 12], [0, 1, 2, 4, 5, 8, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 8, 11, 12], [0, 1, 3, 4, 5, 8, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 8, 11, 12], [0, 1, 5, 4, 3, 9, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 8, 11, 12], [0, 6, 11, 13, 8, 5, 3, 10]⟩
]

/-- Group `7` of `modelsShard3_c37`: entries `1979` to `1982` of `enumMode1Models` (`4` models). -/
def modelsShard3_c37_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 8, 11, 12], [0, 1, 2, 4, 6, 8, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 6, 8, 11, 12], [0, 4, 3, 1, 10, 7, 15, 14]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 6, 8, 11, 12], [0, 1, 3, 4, 6, 8, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 6, 8, 11, 12], [0, 1, 5, 4, 6, 9, 12, 11]⟩
]

/-- Chunk `37` of `modelsShard3`: entries `1951` to `1982` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c37_g0 ++ … ++ modelsShard3_c37_g7`.
The theorem `certsShard3_c37_ok` in `Cert3/Part16.lean` checks it with `checkModelList`. -/
def modelsShard3_c37 : List ModelSpec :=
  modelsShard3_c37_g0 ++ modelsShard3_c37_g1 ++ modelsShard3_c37_g2 ++ modelsShard3_c37_g3 ++ modelsShard3_c37_g4 ++ modelsShard3_c37_g5 ++ modelsShard3_c37_g6 ++ modelsShard3_c37_g7

/-- Group `0` of `modelsShard3_c38`: entries `1983` to `1986` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 4, 5, 6, 8, 11, 12], [0, 1, 4, 5, 6, 8, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 6, 8, 11, 12], [0, 1, 4, 3, 6, 9, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 6, 8, 11, 12], [0, 6, 13, 8, 2, 5, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 8, 11, 12], [0, 3, 2, 1, 7, 10, 13, 14]⟩
]

/-- Group `1` of `modelsShard3_c38`: entries `1987` to `1990` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 8, 11, 12], [0, 3, 4, 5, 6, 8, 11, 12]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 8, 11, 12], [0, 11, 13, 8, 2, 5, 3, 10]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 8, 11, 12], [0, 8, 13, 11, 2, 7, 10, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 7, 8, 11, 12], [0, 1, 4, 5, 7, 8, 11, 12]⟩
]

/-- Group `2` of `modelsShard3_c38`: entries `1991` to `1994` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 4, 5, 7, 8, 11, 12], [0, 1, 4, 3, 10, 9, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 7, 8, 11, 12], [0, 6, 13, 8, 9, 5, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 8, 11, 12], [0, 3, 2, 1, 6, 10, 13, 14]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 8, 11, 12], [0, 3, 4, 5, 7, 8, 11, 12]⟩
]

/-- Group `3` of `modelsShard3_c38`: entries `1995` to `1998` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g3 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 7, 8, 11, 12], [0, 8, 13, 11, 12, 7, 10, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 7, 8, 11, 12], [0, 1, 4, 6, 7, 8, 11, 12]⟩,
  ⟨8, 0, 0, [0, 4, 5, 6, 7, 8, 11, 12], [0, 1, 2, 10, 6, 7, 15, 14]⟩,
  ⟨8, 0, 0, [0, 4, 5, 6, 7, 8, 11, 12], [0, 4, 3, 6, 10, 9, 12, 11]⟩
]

/-- Group `4` of `modelsShard3_c38`: entries `1999` to `2002` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g4 : List ModelSpec := [
  ⟨8, 0, 0, [1, 4, 5, 6, 7, 8, 11, 12], [0, 13, 8, 2, 9, 5, 3, 10]⟩,
  ⟨8, 0, 0, [2, 4, 5, 6, 7, 8, 11, 12], [0, 13, 11, 2, 12, 7, 10, 3]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 7, 9, 11, 12], [0, 1, 2, 4, 7, 9, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 9, 11, 12], [0, 1, 3, 4, 7, 9, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c38`: entries `2003` to `2006` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 9, 11, 12], [0, 1, 5, 4, 10, 8, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 9, 11, 12], [0, 6, 11, 13, 9, 7, 3, 10]⟩,
  ⟨8, 0, 0, [0, 1, 4, 5, 7, 9, 11, 12], [0, 1, 4, 5, 7, 9, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 7, 9, 11, 12], [0, 1, 4, 3, 10, 8, 12, 11]⟩
]

/-- Group `6` of `modelsShard3_c38`: entries `2007` to `2010` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g6 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 5, 7, 9, 11, 12], [0, 6, 13, 8, 9, 7, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 9, 11, 12], [0, 3, 4, 5, 7, 9, 11, 12]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 7, 9, 11, 12], [0, 8, 13, 11, 12, 5, 10, 3]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 7, 9, 11, 12], [0, 1, 4, 6, 7, 9, 11, 12]⟩
]

/-- Group `7` of `modelsShard3_c38`: entries `2011` to `2014` of `enumMode1Models` (`4` models). -/
def modelsShard3_c38_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 4, 6, 7, 9, 11, 12], [0, 1, 4, 6, 10, 8, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 6, 7, 9, 11, 12], [0, 6, 13, 2, 9, 7, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 9, 11, 12], [0, 3, 4, 6, 7, 9, 11, 12]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 9, 11, 12], [0, 11, 13, 2, 9, 7, 3, 10]⟩
]

/-- Chunk `38` of `modelsShard3`: entries `1983` to `2014` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c38_g0 ++ … ++ modelsShard3_c38_g7`.
The theorem `certsShard3_c38_ok` in `Cert3/Part17.lean` checks it with `checkModelList`. -/
def modelsShard3_c38 : List ModelSpec :=
  modelsShard3_c38_g0 ++ modelsShard3_c38_g1 ++ modelsShard3_c38_g2 ++ modelsShard3_c38_g3 ++ modelsShard3_c38_g4 ++ modelsShard3_c38_g5 ++ modelsShard3_c38_g6 ++ modelsShard3_c38_g7

/-- Group `0` of `modelsShard3_c39`: entries `2015` to `2018` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g0 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 9, 11, 12], [0, 8, 13, 2, 12, 5, 10, 3]⟩,
  ⟨8, 0, 0, [0, 4, 5, 6, 7, 9, 11, 12], [0, 4, 3, 6, 10, 8, 12, 11]⟩,
  ⟨8, 0, 0, [1, 4, 5, 6, 7, 9, 11, 12], [0, 13, 8, 2, 9, 7, 3, 10]⟩,
  ⟨8, 0, 0, [2, 4, 5, 6, 7, 9, 11, 12], [0, 13, 11, 2, 12, 5, 10, 3]⟩
]

/-- Group `1` of `modelsShard3_c39`: entries `2019` to `2022` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 2, 4, 8, 9, 11, 12], [0, 1, 2, 4, 8, 9, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 8, 9, 11, 12], [0, 1, 3, 4, 8, 9, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 8, 9, 11, 12], [0, 1, 5, 4, 9, 8, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 8, 9, 11, 12], [0, 6, 11, 13, 5, 7, 3, 10]⟩
]

/-- Group `2` of `modelsShard3_c39`: entries `2023` to `2026` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 5, 8, 9, 11, 12], [0, 3, 4, 5, 8, 9, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 8, 9, 11, 12], [0, 1, 4, 6, 8, 9, 11, 12]⟩,
  ⟨8, 0, 0, [1, 2, 4, 6, 8, 9, 11, 12], [0, 6, 13, 2, 5, 7, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 8, 9, 11, 12], [0, 3, 4, 6, 8, 9, 11, 12]⟩
]

/-- Group `3` of `modelsShard3_c39`: entries `2027` to `2030` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g3 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 4, 6, 8, 9, 11, 12], [0, 11, 13, 2, 5, 7, 3, 10]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 8, 9, 11, 12], [0, 8, 13, 2, 7, 5, 10, 3]⟩,
  ⟨8, 0, 0, [3, 4, 5, 6, 8, 9, 11, 12], [0, 7, 14, 10, 1, 13, 15, 2]⟩,
  ⟨8, 0, 0, [0, 1, 4, 7, 8, 9, 11, 12], [0, 1, 4, 7, 8, 9, 11, 12]⟩
]

/-- Group `4` of `modelsShard3_c39`: entries `2031` to `2034` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 4, 7, 8, 9, 11, 12], [0, 1, 4, 10, 9, 8, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 7, 8, 9, 11, 12], [0, 6, 13, 9, 5, 7, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 7, 8, 9, 11, 12], [0, 3, 4, 7, 8, 9, 11, 12]⟩,
  ⟨8, 0, 0, [0, 4, 5, 7, 8, 9, 11, 12], [0, 4, 3, 10, 9, 8, 12, 11]⟩
]

/-- Group `5` of `modelsShard3_c39`: entries `2035` to `2038` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g5 : List ModelSpec := [
  ⟨8, 0, 0, [2, 4, 5, 7, 8, 9, 11, 12], [0, 13, 11, 12, 7, 5, 10, 3]⟩,
  ⟨8, 0, 0, [0, 4, 6, 7, 8, 9, 11, 12], [0, 4, 6, 7, 8, 9, 11, 12]⟩,
  ⟨8, 0, 0, [1, 4, 6, 7, 8, 9, 11, 12], [0, 13, 2, 9, 5, 7, 3, 10]⟩,
  ⟨8, 0, 0, [2, 4, 6, 7, 8, 9, 11, 12], [0, 13, 2, 12, 7, 5, 10, 3]⟩
]

/-- Group `6` of `modelsShard3_c39`: entries `2039` to `2042` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g6 : List ModelSpec := [
  ⟨8, 0, 0, [3, 4, 6, 7, 8, 9, 11, 12], [0, 7, 10, 6, 1, 13, 15, 2]⟩,
  ⟨8, 0, 0, [4, 5, 6, 7, 8, 9, 11, 12], [0, 7, 14, 5, 9, 8, 12, 11]⟩,
  ⟨8, 0, 0, [0, 1, 2, 4, 7, 10, 11, 12], [0, 1, 2, 4, 7, 10, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 10, 11, 12], [0, 1, 3, 4, 7, 10, 11, 12]⟩
]

/-- Group `7` of `modelsShard3_c39`: entries `2043` to `2046` of `enumMode1Models` (`4` models). -/
def modelsShard3_c39_g7 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 10, 11, 12], [0, 1, 5, 4, 10, 7, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 10, 11, 12], [0, 6, 11, 13, 9, 12, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 7, 10, 11, 12], [0, 3, 4, 5, 7, 10, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 4, 6, 7, 10, 11, 12], [0, 1, 4, 6, 7, 10, 11, 12]⟩
]

/-- Chunk `39` of `modelsShard3`: entries `2015` to `2046` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c39_g0 ++ … ++ modelsShard3_c39_g7`.
The theorem `certsShard3_c39_ok` in `Cert3/Part17.lean` checks it with `checkModelList`. -/
def modelsShard3_c39 : List ModelSpec :=
  modelsShard3_c39_g0 ++ modelsShard3_c39_g1 ++ modelsShard3_c39_g2 ++ modelsShard3_c39_g3 ++ modelsShard3_c39_g4 ++ modelsShard3_c39_g5 ++ modelsShard3_c39_g6 ++ modelsShard3_c39_g7

/-- Group `0` of `modelsShard3_c40`: entries `2047` to `2050` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g0 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 6, 7, 10, 11, 12], [0, 6, 13, 2, 9, 12, 3, 10]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 10, 11, 12], [0, 3, 4, 6, 7, 10, 11, 12]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 10, 11, 12], [0, 11, 13, 2, 9, 12, 3, 10]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 10, 11, 12], [0, 8, 13, 2, 12, 9, 10, 3]⟩
]

/-- Group `1` of `modelsShard3_c40`: entries `2051` to `2054` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 4, 7, 8, 10, 11, 12], [0, 1, 4, 7, 8, 10, 11, 12]⟩,
  ⟨8, 0, 0, [0, 2, 4, 7, 8, 10, 11, 12], [0, 1, 4, 10, 9, 7, 12, 11]⟩,
  ⟨8, 0, 0, [1, 2, 4, 7, 8, 10, 11, 12], [0, 6, 13, 9, 5, 12, 3, 10]⟩,
  ⟨8, 0, 0, [1, 3, 4, 7, 8, 10, 11, 12], [0, 11, 13, 9, 5, 12, 3, 10]⟩
]

/-- Group `2` of `modelsShard3_c40`: entries `2055` to `2058` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 4, 6, 7, 8, 10, 11, 12], [0, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨8, 0, 0, [1, 4, 6, 7, 8, 10, 11, 12], [0, 13, 2, 9, 5, 12, 3, 10]⟩,
  ⟨8, 0, 0, [2, 4, 6, 7, 8, 10, 11, 12], [0, 13, 2, 12, 7, 9, 10, 3]⟩,
  ⟨8, 0, 0, [3, 5, 7, 8, 9, 10, 11, 12], [0, 14, 6, 1, 13, 4, 15, 2]⟩
]

/-- Group `3` of `modelsShard3_c40`: entries `2059` to `2062` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g3 : List ModelSpec := [
  ⟨8, 0, 0, [4, 6, 7, 8, 9, 10, 11, 12], [0, 14, 3, 8, 9, 5, 11, 12]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 9, 13], [0, 1, 3, 4, 5, 7, 9, 13]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 9, 13], [0, 1, 5, 4, 3, 10, 8, 15]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 9, 13], [0, 6, 11, 13, 8, 9, 7, 4]⟩
]

/-- Group `4` of `modelsShard3_c40`: entries `2063` to `2066` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g4 : List ModelSpec := [
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 9, 13], [0, 3, 4, 5, 6, 7, 9, 13]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 9, 13], [0, 11, 13, 8, 2, 9, 7, 4]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 9, 13], [0, 8, 13, 11, 2, 12, 5, 14]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 8, 9, 13], [0, 1, 3, 4, 5, 8, 9, 13]⟩
]

/-- Group `5` of `modelsShard3_c40`: entries `2067` to `2070` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g5 : List ModelSpec := [
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 8, 9, 13], [0, 1, 5, 4, 3, 9, 8, 15]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 8, 9, 13], [0, 6, 11, 13, 8, 5, 7, 4]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 8, 9, 13], [0, 11, 13, 8, 2, 5, 7, 4]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 8, 9, 13], [0, 8, 13, 11, 2, 7, 5, 14]⟩
]

/-- Group `6` of `modelsShard3_c40`: entries `2071` to `2074` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g6 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 4, 5, 7, 8, 9, 13], [0, 1, 4, 5, 7, 8, 9, 13]⟩,
  ⟨8, 0, 0, [2, 4, 5, 6, 7, 8, 9, 13], [0, 13, 11, 2, 12, 7, 5, 14]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 7, 10, 13], [0, 1, 3, 4, 5, 7, 10, 13]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 10, 13], [0, 1, 5, 4, 3, 10, 7, 15]⟩
]

/-- Group `7` of `modelsShard3_c40`: entries `2075` to `2078` of `enumMode1Models` (`4` models). -/
def modelsShard3_c40_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 10, 13], [0, 6, 11, 13, 8, 9, 12, 4]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 10, 13], [0, 3, 4, 5, 6, 7, 10, 13]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 7, 10, 13], [0, 11, 13, 8, 2, 9, 12, 4]⟩,
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 7, 10, 13], [0, 8, 13, 11, 2, 12, 9, 14]⟩
]

/-- Chunk `40` of `modelsShard3`: entries `2047` to `2078` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c40_g0 ++ … ++ modelsShard3_c40_g7`.
The theorem `certsShard3_c40_ok` in `Cert3/Part18.lean` checks it with `checkModelList`. -/
def modelsShard3_c40 : List ModelSpec :=
  modelsShard3_c40_g0 ++ modelsShard3_c40_g1 ++ modelsShard3_c40_g2 ++ modelsShard3_c40_g3 ++ modelsShard3_c40_g4 ++ modelsShard3_c40_g5 ++ modelsShard3_c40_g6 ++ modelsShard3_c40_g7

/-- Group `0` of `modelsShard3_c41`: entries `2079` to `2082` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g0 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 5, 8, 10, 13], [0, 1, 3, 4, 5, 8, 10, 13]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 8, 10, 13], [0, 6, 11, 13, 8, 5, 12, 4]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 8, 10, 13], [0, 3, 4, 5, 6, 8, 10, 13]⟩,
  ⟨8, 0, 0, [1, 3, 4, 5, 6, 8, 10, 13], [0, 11, 13, 8, 2, 5, 12, 4]⟩
]

/-- Group `1` of `modelsShard3_c41`: entries `2083` to `2086` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g1 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 8, 10, 13], [0, 8, 13, 11, 2, 7, 9, 14]⟩,
  ⟨8, 0, 0, [0, 4, 5, 6, 7, 8, 10, 13], [0, 4, 3, 6, 10, 9, 7, 15]⟩,
  ⟨8, 0, 0, [1, 4, 5, 6, 7, 8, 10, 13], [0, 13, 8, 2, 9, 5, 12, 4]⟩,
  ⟨8, 0, 0, [2, 4, 5, 6, 7, 8, 10, 13], [0, 13, 11, 2, 12, 7, 9, 14]⟩
]

/-- Group `2` of `modelsShard3_c41`: entries `2087` to `2090` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g2 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 9, 10, 13], [0, 6, 11, 13, 9, 7, 12, 4]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 9, 10, 13], [0, 3, 4, 6, 7, 9, 10, 13]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 7, 9, 10, 13], [0, 11, 13, 2, 9, 7, 12, 4]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 9, 10, 13], [0, 8, 13, 2, 12, 5, 9, 14]⟩
]

/-- Group `3` of `modelsShard3_c41`: entries `2091` to `2094` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g3 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 8, 9, 10, 13], [0, 1, 3, 4, 8, 9, 10, 13]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 8, 9, 10, 13], [0, 3, 4, 6, 8, 9, 10, 13]⟩,
  ⟨8, 0, 0, [1, 3, 4, 6, 8, 9, 10, 13], [0, 11, 13, 2, 5, 7, 12, 4]⟩,
  ⟨8, 0, 0, [2, 3, 4, 6, 8, 9, 10, 13], [0, 8, 13, 2, 7, 5, 9, 14]⟩
]

/-- Group `4` of `modelsShard3_c41`: entries `2095` to `2098` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g4 : List ModelSpec := [
  ⟨8, 0, 0, [1, 4, 6, 7, 8, 9, 10, 13], [0, 13, 2, 9, 5, 7, 12, 4]⟩,
  ⟨8, 0, 0, [2, 4, 6, 7, 8, 9, 10, 13], [0, 13, 2, 12, 7, 5, 9, 14]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 7, 11, 13], [0, 1, 5, 4, 3, 10, 12, 15]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 11, 13], [0, 6, 11, 13, 8, 9, 3, 4]⟩
]

/-- Group `5` of `modelsShard3_c41`: entries `2099` to `2102` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g5 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 5, 6, 8, 11, 13], [0, 8, 13, 11, 2, 7, 10, 14]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 9, 11, 13], [0, 1, 3, 4, 7, 9, 11, 13]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 7, 9, 11, 13], [0, 1, 5, 4, 10, 8, 12, 15]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 9, 11, 13], [0, 6, 11, 13, 9, 7, 3, 4]⟩
]

/-- Group `6` of `modelsShard3_c41`: entries `2103` to `2106` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g6 : List ModelSpec := [
  ⟨8, 0, 0, [2, 3, 4, 6, 7, 9, 11, 13], [0, 8, 13, 2, 12, 5, 10, 14]⟩,
  ⟨8, 0, 0, [0, 1, 3, 4, 7, 10, 11, 13], [0, 1, 3, 4, 7, 10, 11, 13]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 10, 11, 13], [0, 6, 11, 13, 9, 12, 3, 4]⟩,
  ⟨8, 0, 0, [0, 3, 4, 6, 7, 10, 11, 13], [0, 3, 4, 6, 7, 10, 11, 13]⟩
]

/-- Group `7` of `modelsShard3_c41`: entries `2107` to `2110` of `enumMode1Models` (`4` models). -/
def modelsShard3_c41_g7 : List ModelSpec := [
  ⟨8, 0, 0, [1, 3, 4, 6, 8, 10, 11, 13], [0, 11, 13, 2, 5, 12, 3, 4]⟩,
  ⟨8, 0, 0, [2, 4, 6, 7, 8, 10, 11, 13], [0, 13, 2, 12, 7, 9, 10, 14]⟩,
  ⟨8, 0, 0, [0, 2, 3, 4, 5, 10, 12, 13], [0, 1, 5, 4, 3, 7, 11, 15]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 10, 12, 13], [0, 3, 4, 5, 6, 10, 12, 13]⟩
]

/-- Chunk `41` of `modelsShard3`: entries `2079` to `2110` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c41_g0 ++ … ++ modelsShard3_c41_g7`.
The theorem `certsShard3_c41_ok` in `Cert3/Part18.lean` checks it with `checkModelList`. -/
def modelsShard3_c41 : List ModelSpec :=
  modelsShard3_c41_g0 ++ modelsShard3_c41_g1 ++ modelsShard3_c41_g2 ++ modelsShard3_c41_g3 ++ modelsShard3_c41_g4 ++ modelsShard3_c41_g5 ++ modelsShard3_c41_g6 ++ modelsShard3_c41_g7

/-- Group `0` of `modelsShard3_c42`: entries `2111` to `2114` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g0 : List ModelSpec := [
  ⟨8, 0, 0, [1, 2, 4, 5, 7, 10, 12, 13], [0, 6, 13, 8, 9, 12, 10, 4]⟩,
  ⟨8, 0, 0, [0, 2, 4, 5, 8, 10, 12, 13], [0, 1, 4, 3, 9, 7, 11, 15]⟩,
  ⟨8, 0, 0, [1, 2, 4, 5, 8, 10, 12, 13], [0, 6, 13, 8, 5, 12, 10, 4]⟩,
  ⟨8, 0, 0, [2, 4, 6, 7, 9, 10, 12, 13], [0, 13, 2, 12, 5, 9, 3, 14]⟩
]

/-- Group `1` of `modelsShard3_c42`: entries `2115` to `2118` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g1 : List ModelSpec := [
  ⟨8, 0, 0, [0, 1, 3, 4, 10, 11, 12, 13], [0, 1, 3, 4, 10, 11, 12, 13]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 5, 7, 10, 14], [0, 6, 11, 13, 8, 9, 12, 15]⟩,
  ⟨8, 0, 0, [0, 3, 4, 5, 6, 7, 10, 14], [0, 3, 4, 5, 6, 7, 10, 14]⟩,
  ⟨8, 0, 0, [1, 2, 3, 4, 7, 9, 11, 14], [0, 6, 11, 13, 9, 7, 3, 15]⟩
]

/-- Group `2` of `modelsShard3_c42`: entries `2119` to `2122` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g2 : List ModelSpec := [
  ⟨8, 0, 0, [0, 4, 6, 8, 9, 11, 12, 14], [0, 4, 6, 8, 9, 11, 12, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9], [0, 1, 2, 3, 4, 5, 6, 7, 9]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9]⟩
]

/-- Group `3` of `modelsShard3_c42`: entries `2123` to `2126` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g3 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9], [0, 1, 2, 3, 4, 5, 7, 8, 9]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9], [0, 1, 2, 3, 4, 6, 7, 8, 9]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 9], [0, 1, 2, 3, 5, 6, 7, 8, 9]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9], [0, 1, 2, 4, 5, 6, 7, 8, 9]⟩
]

/-- Group `4` of `modelsShard3_c42`: entries `2127` to `2130` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9], [0, 1, 3, 4, 5, 6, 7, 8, 9]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 5, 4, 3, 6, 10, 9, 8]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 6, 11, 13, 8, 2, 9, 5, 7]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10], [0, 1, 2, 3, 4, 5, 6, 7, 10]⟩
]

/-- Group `5` of `modelsShard3_c42`: entries `2131` to `2134` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10], [0, 1, 2, 3, 4, 5, 7, 8, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 10], [0, 1, 2, 3, 4, 6, 7, 8, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 10], [0, 1, 2, 3, 5, 6, 7, 8, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 10], [0, 1, 2, 4, 5, 6, 7, 8, 10]⟩
]

/-- Group `6` of `modelsShard3_c42`: entries `2135` to `2138` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10], [0, 1, 3, 4, 5, 6, 7, 8, 10]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10], [0, 1, 5, 4, 3, 6, 10, 9, 7]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10], [0, 6, 11, 13, 8, 2, 9, 5, 12]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 10], [0, 1, 2, 3, 4, 7, 8, 9, 10]⟩
]

/-- Group `7` of `modelsShard3_c42`: entries `2139` to `2142` of `enumMode1Models` (`4` models). -/
def modelsShard3_c42_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 7, 8, 9, 10], [0, 1, 2, 3, 5, 7, 8, 9, 10]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 10], [0, 1, 3, 4, 5, 7, 8, 9, 10]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 6, 11, 13, 8, 9, 5, 7, 12]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 6, 7, 8, 9, 10], [0, 1, 2, 3, 6, 7, 8, 9, 10]⟩
]

/-- Chunk `42` of `modelsShard3`: entries `2111` to `2142` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c42_g0 ++ … ++ modelsShard3_c42_g7`.
The theorem `certsShard3_c42_ok` in `Cert3/Part19.lean` checks it with `checkModelList`. -/
def modelsShard3_c42 : List ModelSpec :=
  modelsShard3_c42_g0 ++ modelsShard3_c42_g1 ++ modelsShard3_c42_g2 ++ modelsShard3_c42_g3 ++ modelsShard3_c42_g4 ++ modelsShard3_c42_g5 ++ modelsShard3_c42_g6 ++ modelsShard3_c42_g7

/-- Group `0` of `modelsShard3_c43`: entries `2143` to `2146` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 10], [0, 1, 2, 4, 6, 7, 8, 9, 10]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 10], [0, 1, 3, 4, 6, 7, 8, 9, 10]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 5, 4, 6, 10, 9, 8, 7]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 6, 11, 13, 2, 9, 5, 7, 12]⟩
]

/-- Group `1` of `modelsShard3_c43`: entries `2147` to `2150` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g1 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 5, 6, 7, 8, 9, 10], [0, 1, 3, 5, 6, 7, 8, 9, 10]⟩,
  ⟨9, 0, 0, [1, 2, 3, 5, 6, 7, 8, 9, 10], [0, 6, 11, 8, 2, 9, 5, 7, 12]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10], [0, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 10], [0, 11, 13, 8, 2, 9, 5, 7, 12]⟩
]

/-- Group `2` of `modelsShard3_c43`: entries `2151` to `2154` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 11], [0, 1, 2, 3, 4, 5, 6, 7, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 11], [0, 1, 2, 3, 4, 5, 6, 8, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 11], [0, 1, 2, 3, 4, 5, 7, 8, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 11], [0, 1, 2, 3, 4, 6, 7, 8, 11]⟩
]

/-- Group `3` of `modelsShard3_c43`: entries `2155` to `2158` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g3 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 11], [0, 1, 2, 3, 5, 6, 7, 8, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 11], [0, 1, 2, 4, 5, 6, 7, 8, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 11], [0, 1, 3, 4, 5, 6, 7, 8, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 11], [0, 1, 5, 4, 3, 6, 10, 9, 12]⟩
]

/-- Group `4` of `modelsShard3_c43`: entries `2159` to `2162` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g4 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 11], [0, 6, 11, 13, 8, 2, 9, 5, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 9, 11], [0, 1, 2, 3, 4, 5, 6, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 11], [0, 1, 2, 3, 4, 5, 7, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 11], [0, 1, 2, 3, 4, 6, 7, 9, 11]⟩
]

/-- Group `5` of `modelsShard3_c43`: entries `2163` to `2166` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 6, 7, 9, 11], [0, 1, 2, 3, 5, 6, 7, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 7, 9, 11], [0, 1, 2, 4, 5, 6, 7, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 11], [0, 1, 3, 4, 5, 6, 7, 9, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 11], [0, 1, 5, 4, 3, 6, 10, 8, 12]⟩
]

/-- Group `6` of `modelsShard3_c43`: entries `2167` to `2170` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g6 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 11], [0, 6, 11, 13, 8, 2, 9, 7, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 11], [0, 1, 2, 3, 4, 5, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 11], [0, 1, 2, 3, 4, 6, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 8, 9, 11], [0, 1, 2, 4, 5, 6, 8, 9, 11]⟩
]

/-- Group `7` of `modelsShard3_c43`: entries `2171` to `2174` of `enumMode1Models` (`4` models). -/
def modelsShard3_c43_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 11], [0, 1, 3, 4, 5, 6, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 8, 9, 11], [0, 1, 5, 4, 3, 6, 9, 8, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 11], [0, 6, 11, 13, 8, 2, 5, 7, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 11], [0, 1, 2, 3, 4, 7, 8, 9, 11]⟩
]

/-- Chunk `43` of `modelsShard3`: entries `2143` to `2174` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c43_g0 ++ … ++ modelsShard3_c43_g7`.
The theorem `certsShard3_c43_ok` in `Cert3/Part19.lean` checks it with `checkModelList`. -/
def modelsShard3_c43 : List ModelSpec :=
  modelsShard3_c43_g0 ++ modelsShard3_c43_g1 ++ modelsShard3_c43_g2 ++ modelsShard3_c43_g3 ++ modelsShard3_c43_g4 ++ modelsShard3_c43_g5 ++ modelsShard3_c43_g6 ++ modelsShard3_c43_g7

/-- Group `0` of `modelsShard3_c44`: entries `2175` to `2178` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 7, 8, 9, 11], [0, 1, 2, 3, 5, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9, 11], [0, 1, 2, 4, 5, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 11], [0, 1, 3, 4, 5, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 11], [0, 1, 5, 4, 3, 10, 9, 8, 12]⟩
]

/-- Group `1` of `modelsShard3_c44`: entries `2179` to `2182` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g1 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 11], [0, 6, 11, 13, 8, 9, 5, 7, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 11], [0, 1, 2, 4, 6, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 11], [0, 1, 3, 4, 6, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 11], [0, 1, 5, 4, 6, 10, 9, 8, 12]⟩
]

/-- Group `2` of `modelsShard3_c44`: entries `2183` to `2186` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g2 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 11], [0, 6, 11, 13, 2, 9, 5, 7, 3]⟩,
  ⟨9, 0, 0, [0, 2, 3, 5, 6, 7, 8, 9, 11], [0, 1, 5, 3, 6, 10, 9, 8, 12]⟩,
  ⟨9, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9, 11], [0, 1, 4, 5, 6, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 11], [0, 1, 4, 3, 6, 10, 9, 8, 12]⟩
]

/-- Group `3` of `modelsShard3_c44`: entries `2187` to `2190` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g3 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 4, 5, 6, 7, 8, 9, 11], [0, 6, 13, 8, 2, 9, 5, 7, 3]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 11], [0, 3, 4, 5, 6, 7, 8, 9, 11]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 11], [0, 11, 13, 8, 2, 9, 5, 7, 3]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 8, 13, 11, 2, 12, 7, 5, 10]⟩
]

/-- Group `4` of `modelsShard3_c44`: entries `2191` to `2194` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 10, 11], [0, 1, 2, 3, 4, 5, 6, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 11], [0, 1, 2, 3, 4, 5, 7, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 7, 10, 11], [0, 1, 2, 3, 4, 6, 7, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 7, 10, 11], [0, 1, 2, 4, 5, 6, 7, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c44`: entries `2195` to `2198` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 11], [0, 1, 3, 4, 5, 6, 7, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 10, 11], [0, 1, 5, 4, 3, 6, 10, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10, 11], [0, 6, 11, 13, 8, 2, 9, 12, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 8, 10, 11], [0, 1, 2, 3, 4, 5, 8, 10, 11]⟩
]

/-- Group `6` of `modelsShard3_c44`: entries `2199` to `2202` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 8, 10, 11], [0, 1, 2, 3, 4, 6, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 6, 8, 10, 11], [0, 1, 2, 3, 5, 6, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 8, 10, 11], [0, 1, 2, 4, 5, 6, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 8, 10, 11], [0, 1, 3, 4, 5, 6, 8, 10, 11]⟩
]

/-- Group `7` of `modelsShard3_c44`: entries `2203` to `2206` of `enumMode1Models` (`4` models). -/
def modelsShard3_c44_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 8, 10, 11], [0, 1, 5, 4, 3, 6, 9, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 8, 10, 11], [0, 6, 11, 13, 8, 2, 5, 12, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 8, 10, 11], [0, 1, 2, 3, 4, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 7, 8, 10, 11], [0, 1, 2, 3, 5, 7, 8, 10, 11]⟩
]

/-- Chunk `44` of `modelsShard3`: entries `2175` to `2206` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c44_g0 ++ … ++ modelsShard3_c44_g7`.
The theorem `certsShard3_c44_ok` in `Cert3/Part20.lean` checks it with `checkModelList`. -/
def modelsShard3_c44 : List ModelSpec :=
  modelsShard3_c44_g0 ++ modelsShard3_c44_g1 ++ modelsShard3_c44_g2 ++ modelsShard3_c44_g3 ++ modelsShard3_c44_g4 ++ modelsShard3_c44_g5 ++ modelsShard3_c44_g6 ++ modelsShard3_c44_g7

/-- Group `0` of `modelsShard3_c45`: entries `2207` to `2210` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 7, 8, 10, 11], [0, 1, 2, 4, 5, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 8, 10, 11], [0, 1, 3, 4, 5, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10, 11], [0, 1, 5, 4, 3, 10, 9, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 11], [0, 6, 11, 13, 8, 9, 5, 12, 3]⟩
]

/-- Group `1` of `modelsShard3_c45`: entries `2211` to `2214` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g1 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 8, 10, 11], [0, 1, 2, 4, 6, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 8, 10, 11], [0, 1, 3, 4, 6, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 8, 10, 11], [0, 1, 5, 4, 6, 10, 9, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 8, 10, 11], [0, 6, 11, 13, 2, 9, 5, 12, 3]⟩
]

/-- Group `2` of `modelsShard3_c45`: entries `2215` to `2218` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 5, 6, 7, 8, 10, 11], [0, 1, 3, 5, 6, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 5, 6, 7, 8, 10, 11], [0, 1, 5, 3, 6, 10, 9, 7, 12]⟩,
  ⟨9, 0, 0, [0, 1, 4, 5, 6, 7, 8, 10, 11], [0, 1, 4, 5, 6, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 8, 10, 11], [0, 1, 4, 3, 6, 10, 9, 7, 12]⟩
]

/-- Group `3` of `modelsShard3_c45`: entries `2219` to `2222` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g3 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 4, 5, 6, 7, 8, 10, 11], [0, 6, 13, 8, 2, 9, 5, 12, 3]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 11], [0, 3, 4, 5, 6, 7, 8, 10, 11]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 8, 10, 11], [0, 11, 13, 8, 2, 9, 5, 12, 3]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 8, 10, 11], [0, 8, 13, 11, 2, 12, 7, 9, 10]⟩
]

/-- Group `4` of `modelsShard3_c45`: entries `2223` to `2226` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 9, 10, 11], [0, 1, 2, 3, 4, 5, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 6, 9, 10, 11], [0, 1, 2, 3, 5, 6, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 9, 10, 11], [0, 1, 2, 3, 4, 7, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 7, 9, 10, 11], [0, 1, 2, 3, 5, 7, 9, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c45`: entries `2227` to `2230` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 9, 10, 11], [0, 1, 3, 4, 5, 7, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 9, 10, 11], [0, 1, 5, 4, 3, 10, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 9, 10, 11], [0, 6, 11, 13, 8, 9, 7, 12, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 9, 10, 11], [0, 1, 2, 4, 6, 7, 9, 10, 11]⟩
]

/-- Group `6` of `modelsShard3_c45`: entries `2231` to `2234` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 9, 10, 11], [0, 1, 3, 4, 6, 7, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 9, 10, 11], [0, 1, 5, 4, 6, 10, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 9, 10, 11], [0, 6, 11, 13, 2, 9, 7, 12, 3]⟩,
  ⟨9, 0, 0, [0, 1, 3, 5, 6, 7, 9, 10, 11], [0, 1, 3, 5, 6, 7, 9, 10, 11]⟩
]

/-- Group `7` of `modelsShard3_c45`: entries `2235` to `2238` of `enumMode1Models` (`4` models). -/
def modelsShard3_c45_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 9, 10, 11], [0, 3, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 9, 10, 11], [0, 11, 13, 8, 2, 9, 7, 12, 3]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 9, 10, 11], [0, 8, 13, 11, 2, 12, 5, 9, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 8, 9, 10, 11], [0, 1, 2, 3, 4, 8, 9, 10, 11]⟩
]

/-- Chunk `45` of `modelsShard3`: entries `2207` to `2238` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c45_g0 ++ … ++ modelsShard3_c45_g7`.
The theorem `certsShard3_c45_ok` in `Cert3/Part20.lean` checks it with `checkModelList`. -/
def modelsShard3_c45 : List ModelSpec :=
  modelsShard3_c45_g0 ++ modelsShard3_c45_g1 ++ modelsShard3_c45_g2 ++ modelsShard3_c45_g3 ++ modelsShard3_c45_g4 ++ modelsShard3_c45_g5 ++ modelsShard3_c45_g6 ++ modelsShard3_c45_g7

/-- Group `0` of `modelsShard3_c46`: entries `2239` to `2242` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 5, 8, 9, 10, 11], [0, 1, 2, 3, 5, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 8, 9, 10, 11], [0, 1, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 8, 9, 10, 11], [0, 1, 5, 4, 3, 9, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 8, 9, 10, 11], [0, 6, 11, 13, 8, 5, 7, 12, 3]⟩
]

/-- Group `1` of `modelsShard3_c46`: entries `2243` to `2246` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g1 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 8, 9, 10, 11], [0, 1, 2, 4, 6, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 8, 9, 10, 11], [0, 1, 3, 4, 6, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 8, 9, 10, 11], [0, 1, 5, 4, 6, 9, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 8, 9, 10, 11], [0, 6, 11, 13, 2, 5, 7, 12, 3]⟩
]

/-- Group `2` of `modelsShard3_c46`: entries `2247` to `2250` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 5, 6, 8, 9, 10, 11], [0, 1, 3, 5, 6, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 5, 6, 8, 9, 10, 11], [0, 1, 5, 3, 6, 9, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 5, 6, 8, 9, 10, 11], [0, 6, 11, 8, 2, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 8, 9, 10, 11], [0, 3, 4, 5, 6, 8, 9, 10, 11]⟩
]

/-- Group `3` of `modelsShard3_c46`: entries `2251` to `2254` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g3 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 8, 9, 10, 11], [0, 11, 13, 8, 2, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 8, 13, 11, 2, 7, 5, 9, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 7, 8, 9, 10, 11], [0, 1, 2, 3, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 7, 8, 9, 10, 11], [0, 1, 2, 4, 7, 8, 9, 10, 11]⟩
]

/-- Group `4` of `modelsShard3_c46`: entries `2255` to `2258` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 7, 8, 9, 10, 11], [0, 1, 3, 4, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 7, 8, 9, 10, 11], [0, 1, 5, 4, 10, 9, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 7, 8, 9, 10, 11], [0, 6, 11, 13, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [0, 1, 3, 5, 7, 8, 9, 10, 11], [0, 1, 3, 5, 7, 8, 9, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c46`: entries `2259` to `2262` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 5, 7, 8, 9, 10, 11], [0, 1, 5, 3, 10, 9, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 5, 7, 8, 9, 10, 11], [0, 6, 11, 8, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [0, 1, 4, 5, 7, 8, 9, 10, 11], [0, 1, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 7, 8, 9, 10, 11], [0, 1, 4, 3, 10, 9, 8, 7, 12]⟩
]

/-- Group `6` of `modelsShard3_c46`: entries `2263` to `2266` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g6 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 4, 5, 7, 8, 9, 10, 11], [0, 6, 13, 8, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 7, 8, 9, 10, 11], [0, 3, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 7, 8, 9, 10, 11], [0, 11, 13, 8, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 8, 13, 11, 12, 7, 5, 9, 10]⟩
]

/-- Group `7` of `modelsShard3_c46`: entries `2267` to `2270` of `enumMode1Models` (`4` models). -/
def modelsShard3_c46_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 6, 7, 8, 9, 10, 11], [0, 1, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 1, 4, 6, 7, 8, 9, 10, 11], [0, 1, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 2, 4, 6, 7, 8, 9, 10, 11], [0, 1, 4, 6, 10, 9, 8, 7, 12]⟩,
  ⟨9, 0, 0, [1, 2, 4, 6, 7, 8, 9, 10, 11], [0, 6, 13, 2, 9, 5, 7, 12, 3]⟩
]

/-- Chunk `46` of `modelsShard3`: entries `2239` to `2270` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c46_g0 ++ … ++ modelsShard3_c46_g7`.
The theorem `certsShard3_c46_ok` in `Cert3/Part21.lean` checks it with `checkModelList`. -/
def modelsShard3_c46 : List ModelSpec :=
  modelsShard3_c46_g0 ++ modelsShard3_c46_g1 ++ modelsShard3_c46_g2 ++ modelsShard3_c46_g3 ++ modelsShard3_c46_g4 ++ modelsShard3_c46_g5 ++ modelsShard3_c46_g6 ++ modelsShard3_c46_g7

/-- Group `0` of `modelsShard3_c47`: entries `2271` to `2274` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10, 11], [0, 3, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10, 11], [0, 4, 3, 9, 8, 7, 6, 10, 11]⟩,
  ⟨9, 0, 0, [1, 3, 4, 6, 7, 8, 9, 10, 11], [0, 11, 13, 2, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [2, 3, 4, 6, 7, 8, 9, 10, 11], [0, 8, 13, 2, 12, 7, 5, 9, 10]⟩
]

/-- Group `1` of `modelsShard3_c47`: entries `2275` to `2278` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g1 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 5, 6, 7, 8, 9, 10, 11], [0, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨9, 0, 0, [1, 3, 5, 6, 7, 8, 9, 10, 11], [0, 11, 8, 2, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [2, 3, 5, 6, 7, 8, 9, 10, 11], [0, 8, 11, 2, 12, 7, 5, 9, 10]⟩,
  ⟨9, 0, 0, [0, 4, 5, 6, 7, 8, 9, 10, 11], [0, 4, 3, 6, 10, 9, 8, 7, 12]⟩
]

/-- Group `2` of `modelsShard3_c47`: entries `2279` to `2282` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g2 : List ModelSpec := [
  ⟨9, 0, 0, [1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 13, 8, 2, 9, 5, 7, 12, 3]⟩,
  ⟨9, 0, 0, [2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 13, 11, 2, 12, 7, 5, 9, 10]⟩,
  ⟨9, 0, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 7, 14, 10, 6, 1, 13, 4, 15]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 6, 11, 12], [0, 1, 2, 3, 4, 5, 6, 11, 12]⟩
]

/-- Group `3` of `modelsShard3_c47`: entries `2283` to `2286` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g3 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 11, 12], [0, 1, 2, 3, 4, 5, 7, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 7, 11, 12], [0, 1, 2, 3, 4, 6, 7, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 7, 11, 12], [0, 1, 2, 4, 5, 6, 7, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 11, 12], [0, 1, 3, 4, 5, 6, 7, 11, 12]⟩
]

/-- Group `4` of `modelsShard3_c47`: entries `2287` to `2290` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 11, 12], [0, 1, 5, 4, 3, 6, 10, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 11, 12], [0, 6, 11, 13, 8, 2, 9, 3, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 8, 11, 12], [0, 1, 2, 3, 4, 5, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 6, 8, 11, 12], [0, 1, 2, 3, 4, 6, 8, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c47`: entries `2291` to `2294` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 6, 8, 11, 12], [0, 1, 2, 4, 5, 6, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 8, 11, 12], [0, 1, 3, 4, 5, 6, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 8, 11, 12], [0, 1, 5, 4, 3, 6, 9, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 8, 11, 12], [0, 6, 11, 13, 8, 2, 5, 3, 10]⟩
]

/-- Group `6` of `modelsShard3_c47`: entries `2295` to `2298` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 7, 8, 11, 12], [0, 1, 2, 4, 5, 7, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 8, 11, 12], [0, 1, 3, 4, 5, 7, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 8, 11, 12], [0, 1, 5, 4, 3, 10, 9, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 11, 12], [0, 6, 11, 13, 8, 9, 5, 3, 10]⟩
]

/-- Group `7` of `modelsShard3_c47`: entries `2299` to `2302` of `enumMode1Models` (`4` models). -/
def modelsShard3_c47_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 8, 11, 12], [0, 1, 2, 4, 6, 7, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 4, 5, 6, 7, 8, 11, 12], [0, 1, 4, 5, 6, 7, 8, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 8, 11, 12], [0, 1, 4, 3, 6, 10, 9, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 6, 7, 8, 11, 12], [0, 6, 13, 8, 2, 9, 5, 3, 10]⟩
]

/-- Chunk `47` of `modelsShard3`: entries `2271` to `2302` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c47_g0 ++ … ++ modelsShard3_c47_g7`.
The theorem `certsShard3_c47_ok` in `Cert3/Part21.lean` checks it with `checkModelList`. -/
def modelsShard3_c47 : List ModelSpec :=
  modelsShard3_c47_g0 ++ modelsShard3_c47_g1 ++ modelsShard3_c47_g2 ++ modelsShard3_c47_g3 ++ modelsShard3_c47_g4 ++ modelsShard3_c47_g5 ++ modelsShard3_c47_g6 ++ modelsShard3_c47_g7

/-- Group `0` of `modelsShard3_c48`: entries `2303` to `2306` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 8, 11, 12], [0, 3, 2, 1, 7, 6, 10, 13, 14]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 8, 11, 12], [0, 3, 4, 5, 6, 7, 8, 11, 12]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 8, 11, 12], [0, 11, 13, 8, 2, 9, 5, 3, 10]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 8, 11, 12], [0, 8, 13, 11, 2, 12, 7, 10, 3]⟩
]

/-- Group `1` of `modelsShard3_c48`: entries `2307` to `2310` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g1 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 9, 11, 12], [0, 1, 2, 3, 4, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 7, 9, 11, 12], [0, 1, 2, 4, 5, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 9, 11, 12], [0, 1, 3, 4, 5, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 9, 11, 12], [0, 1, 5, 4, 3, 10, 8, 12, 11]⟩
]

/-- Group `2` of `modelsShard3_c48`: entries `2311` to `2314` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g2 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 9, 11, 12], [0, 6, 11, 13, 8, 9, 7, 3, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 9, 11, 12], [0, 1, 2, 4, 6, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 9, 11, 12], [0, 1, 3, 4, 6, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 9, 11, 12], [0, 1, 5, 4, 6, 10, 8, 12, 11]⟩
]

/-- Group `3` of `modelsShard3_c48`: entries `2315` to `2318` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g3 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 9, 11, 12], [0, 6, 11, 13, 2, 9, 7, 3, 10]⟩,
  ⟨9, 0, 0, [0, 1, 4, 5, 6, 7, 9, 11, 12], [0, 1, 4, 5, 6, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 9, 11, 12], [0, 1, 4, 3, 6, 10, 8, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 6, 7, 9, 11, 12], [0, 6, 13, 8, 2, 9, 7, 3, 10]⟩
]

/-- Group `4` of `modelsShard3_c48`: entries `2319` to `2322` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 9, 11, 12], [0, 3, 4, 5, 6, 7, 9, 11, 12]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 9, 11, 12], [0, 11, 13, 8, 2, 9, 7, 3, 10]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 9, 11, 12], [0, 8, 13, 11, 2, 12, 5, 10, 3]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 8, 9, 11, 12], [0, 1, 2, 3, 4, 8, 9, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c48`: entries `2323` to `2326` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 8, 9, 11, 12], [0, 1, 3, 4, 5, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 8, 9, 11, 12], [0, 6, 11, 13, 8, 5, 7, 3, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 8, 9, 11, 12], [0, 1, 2, 4, 6, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 8, 9, 11, 12], [0, 1, 3, 4, 6, 8, 9, 11, 12]⟩
]

/-- Group `6` of `modelsShard3_c48`: entries `2327` to `2330` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 8, 9, 11, 12], [0, 1, 5, 4, 6, 9, 8, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 8, 9, 11, 12], [0, 6, 11, 13, 2, 5, 7, 3, 10]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 8, 9, 11, 12], [0, 3, 4, 5, 6, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 8, 9, 11, 12], [0, 11, 13, 8, 2, 5, 7, 3, 10]⟩
]

/-- Group `7` of `modelsShard3_c48`: entries `2331` to `2334` of `enumMode1Models` (`4` models). -/
def modelsShard3_c48_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 7, 8, 9, 11, 12], [0, 1, 2, 4, 7, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 7, 8, 9, 11, 12], [0, 1, 3, 4, 7, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 7, 8, 9, 11, 12], [0, 1, 5, 4, 10, 9, 8, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 7, 8, 9, 11, 12], [0, 6, 11, 13, 9, 5, 7, 3, 10]⟩
]

/-- Chunk `48` of `modelsShard3`: entries `2303` to `2334` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c48_g0 ++ … ++ modelsShard3_c48_g7`.
The theorem `certsShard3_c48_ok` in `Cert3/Part22.lean` checks it with `checkModelList`. -/
def modelsShard3_c48 : List ModelSpec :=
  modelsShard3_c48_g0 ++ modelsShard3_c48_g1 ++ modelsShard3_c48_g2 ++ modelsShard3_c48_g3 ++ modelsShard3_c48_g4 ++ modelsShard3_c48_g5 ++ modelsShard3_c48_g6 ++ modelsShard3_c48_g7

/-- Group `0` of `modelsShard3_c49`: entries `2335` to `2338` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 4, 5, 7, 8, 9, 11, 12], [0, 1, 4, 5, 7, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 7, 8, 9, 11, 12], [0, 1, 4, 3, 10, 9, 8, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 7, 8, 9, 11, 12], [0, 6, 13, 8, 9, 5, 7, 3, 10]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 7, 8, 9, 11, 12], [0, 3, 4, 5, 7, 8, 9, 11, 12]⟩
]

/-- Group `1` of `modelsShard3_c49`: entries `2339` to `2342` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g1 : List ModelSpec := [
  ⟨9, 0, 0, [2, 3, 4, 5, 7, 8, 9, 11, 12], [0, 8, 13, 11, 12, 7, 5, 10, 3]⟩,
  ⟨9, 0, 0, [0, 1, 4, 6, 7, 8, 9, 11, 12], [0, 1, 4, 6, 7, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 4, 6, 7, 8, 9, 11, 12], [0, 1, 4, 6, 10, 9, 8, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 4, 6, 7, 8, 9, 11, 12], [0, 6, 13, 2, 9, 5, 7, 3, 10]⟩
]

/-- Group `2` of `modelsShard3_c49`: entries `2343` to `2346` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 8, 9, 11, 12], [0, 3, 4, 6, 7, 8, 9, 11, 12]⟩,
  ⟨9, 0, 0, [1, 3, 4, 6, 7, 8, 9, 11, 12], [0, 11, 13, 2, 9, 5, 7, 3, 10]⟩,
  ⟨9, 0, 0, [2, 3, 4, 6, 7, 8, 9, 11, 12], [0, 8, 13, 2, 12, 7, 5, 10, 3]⟩,
  ⟨9, 0, 0, [0, 4, 5, 6, 7, 8, 9, 11, 12], [0, 4, 3, 6, 10, 9, 8, 12, 11]⟩
]

/-- Group `3` of `modelsShard3_c49`: entries `2347` to `2350` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g3 : List ModelSpec := [
  ⟨9, 0, 0, [1, 4, 5, 6, 7, 8, 9, 11, 12], [0, 13, 8, 2, 9, 5, 7, 3, 10]⟩,
  ⟨9, 0, 0, [2, 4, 5, 6, 7, 8, 9, 11, 12], [0, 13, 11, 2, 12, 7, 5, 10, 3]⟩,
  ⟨9, 0, 0, [3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 7, 14, 10, 6, 1, 13, 15, 2]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 10, 11, 12], [0, 1, 2, 3, 4, 7, 10, 11, 12]⟩
]

/-- Group `4` of `modelsShard3_c49`: entries `2351` to `2354` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 10, 11, 12], [0, 1, 3, 4, 5, 7, 10, 11, 12]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 10, 11, 12], [0, 6, 11, 13, 8, 9, 12, 3, 10]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 6, 7, 10, 11, 12], [0, 1, 2, 4, 6, 7, 10, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 10, 11, 12], [0, 1, 3, 4, 6, 7, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c49`: entries `2355` to `2358` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 10, 11, 12], [0, 1, 5, 4, 6, 10, 7, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 10, 11, 12], [0, 6, 11, 13, 2, 9, 12, 3, 10]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 10, 11, 12], [0, 3, 4, 5, 6, 7, 10, 11, 12]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 10, 11, 12], [0, 11, 13, 8, 2, 9, 12, 3, 10]⟩
]

/-- Group `6` of `modelsShard3_c49`: entries `2359` to `2362` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 7, 8, 10, 11, 12], [0, 1, 2, 4, 7, 8, 10, 11, 12]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 7, 8, 10, 11, 12], [0, 1, 3, 4, 7, 8, 10, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 7, 8, 10, 11, 12], [0, 1, 5, 4, 10, 9, 7, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 7, 8, 10, 11, 12], [0, 6, 11, 13, 9, 5, 12, 3, 10]⟩
]

/-- Group `7` of `modelsShard3_c49`: entries `2363` to `2366` of `enumMode1Models` (`4` models). -/
def modelsShard3_c49_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 4, 5, 7, 8, 10, 11, 12], [0, 1, 4, 5, 7, 8, 10, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 7, 8, 10, 11, 12], [0, 1, 4, 3, 10, 9, 7, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 7, 8, 10, 11, 12], [0, 6, 13, 8, 9, 5, 12, 3, 10]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 7, 8, 10, 11, 12], [0, 3, 4, 5, 7, 8, 10, 11, 12]⟩
]

/-- Chunk `49` of `modelsShard3`: entries `2335` to `2366` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c49_g0 ++ … ++ modelsShard3_c49_g7`.
The theorem `certsShard3_c49_ok` in `Cert3/Part22.lean` checks it with `checkModelList`. -/
def modelsShard3_c49 : List ModelSpec :=
  modelsShard3_c49_g0 ++ modelsShard3_c49_g1 ++ modelsShard3_c49_g2 ++ modelsShard3_c49_g3 ++ modelsShard3_c49_g4 ++ modelsShard3_c49_g5 ++ modelsShard3_c49_g6 ++ modelsShard3_c49_g7

/-- Group `0` of `modelsShard3_c50`: entries `2367` to `2370` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g0 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 5, 7, 8, 10, 11, 12], [0, 11, 13, 8, 9, 5, 12, 3, 10]⟩,
  ⟨9, 0, 0, [0, 1, 4, 6, 7, 8, 10, 11, 12], [0, 1, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨9, 0, 0, [0, 2, 4, 6, 7, 8, 10, 11, 12], [0, 1, 4, 6, 10, 9, 7, 12, 11]⟩,
  ⟨9, 0, 0, [1, 2, 4, 6, 7, 8, 10, 11, 12], [0, 6, 13, 2, 9, 5, 12, 3, 10]⟩
]

/-- Group `1` of `modelsShard3_c50`: entries `2371` to `2374` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g1 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 8, 10, 11, 12], [0, 3, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨9, 0, 0, [1, 3, 4, 6, 7, 8, 10, 11, 12], [0, 11, 13, 2, 9, 5, 12, 3, 10]⟩,
  ⟨9, 0, 0, [2, 3, 4, 6, 7, 8, 10, 11, 12], [0, 8, 13, 2, 12, 7, 9, 10, 3]⟩,
  ⟨9, 0, 0, [0, 4, 5, 6, 7, 8, 10, 11, 12], [0, 4, 3, 6, 10, 9, 7, 12, 11]⟩
]

/-- Group `2` of `modelsShard3_c50`: entries `2375` to `2378` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g2 : List ModelSpec := [
  ⟨9, 0, 0, [1, 4, 5, 6, 7, 8, 10, 11, 12], [0, 13, 8, 2, 9, 5, 12, 3, 10]⟩,
  ⟨9, 0, 0, [2, 4, 5, 6, 7, 8, 10, 11, 12], [0, 13, 11, 2, 12, 7, 9, 10, 3]⟩,
  ⟨9, 0, 0, [0, 1, 4, 7, 8, 9, 10, 11, 12], [0, 1, 4, 7, 8, 9, 10, 11, 12]⟩,
  ⟨9, 0, 0, [1, 2, 4, 7, 8, 9, 10, 11, 12], [0, 6, 13, 9, 5, 7, 12, 3, 10]⟩
]

/-- Group `3` of `modelsShard3_c50`: entries `2379` to `2382` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g3 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 5, 7, 8, 9, 10, 11, 12], [0, 3, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨9, 0, 0, [0, 4, 6, 7, 8, 9, 10, 11, 12], [0, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨9, 0, 0, [1, 4, 6, 7, 8, 9, 10, 11, 12], [0, 13, 2, 9, 5, 7, 12, 3, 10]⟩,
  ⟨9, 0, 0, [3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 7, 10, 6, 1, 13, 4, 15, 2]⟩
]

/-- Group `4` of `modelsShard3_c50`: entries `2383` to `2386` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 13], [0, 1, 2, 3, 4, 5, 7, 9, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 13], [0, 1, 3, 4, 5, 6, 7, 9, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 13], [0, 1, 5, 4, 3, 6, 10, 8, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 13], [0, 6, 11, 13, 8, 2, 9, 7, 4]⟩
]

/-- Group `5` of `modelsShard3_c50`: entries `2387` to `2390` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 13], [0, 1, 2, 3, 4, 5, 8, 9, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 13], [0, 1, 3, 4, 5, 6, 8, 9, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 8, 9, 13], [0, 1, 5, 4, 3, 6, 9, 8, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 13], [0, 6, 11, 13, 8, 2, 5, 7, 4]⟩
]

/-- Group `6` of `modelsShard3_c50`: entries `2391` to `2394` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9, 13], [0, 1, 2, 4, 5, 7, 8, 9, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 13], [0, 1, 5, 4, 3, 10, 9, 8, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 13], [0, 6, 11, 13, 8, 9, 5, 7, 4]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 13], [0, 1, 4, 3, 6, 10, 9, 8, 15]⟩
]

/-- Group `7` of `modelsShard3_c50`: entries `2395` to `2398` of `enumMode1Models` (`4` models). -/
def modelsShard3_c50_g7 : List ModelSpec := [
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 13], [0, 8, 13, 11, 2, 12, 7, 5, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 13], [0, 1, 2, 3, 4, 5, 7, 10, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 13], [0, 1, 3, 4, 5, 6, 7, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 10, 13], [0, 1, 5, 4, 3, 6, 10, 7, 15]⟩
]

/-- Chunk `50` of `modelsShard3`: entries `2367` to `2398` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c50_g0 ++ … ++ modelsShard3_c50_g7`.
The theorem `certsShard3_c50_ok` in `Cert3/Part23.lean` checks it with `checkModelList`. -/
def modelsShard3_c50 : List ModelSpec :=
  modelsShard3_c50_g0 ++ modelsShard3_c50_g1 ++ modelsShard3_c50_g2 ++ modelsShard3_c50_g3 ++ modelsShard3_c50_g4 ++ modelsShard3_c50_g5 ++ modelsShard3_c50_g6 ++ modelsShard3_c50_g7

/-- Group `0` of `modelsShard3_c51`: entries `2399` to `2402` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g0 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10, 13], [0, 6, 11, 13, 8, 2, 9, 12, 4]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 8, 10, 13], [0, 1, 2, 3, 4, 5, 8, 10, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 8, 10, 13], [0, 1, 3, 4, 5, 6, 8, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 8, 10, 13], [0, 1, 5, 4, 3, 6, 9, 7, 15]⟩
]

/-- Group `1` of `modelsShard3_c51`: entries `2403` to `2406` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g1 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 8, 10, 13], [0, 6, 11, 13, 8, 2, 5, 12, 4]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 8, 10, 13], [0, 1, 3, 4, 5, 7, 8, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10, 13], [0, 1, 5, 4, 3, 10, 9, 7, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 13], [0, 6, 11, 13, 8, 9, 5, 12, 4]⟩
]

/-- Group `2` of `modelsShard3_c51`: entries `2407` to `2410` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 4, 5, 6, 7, 8, 10, 13], [0, 1, 4, 5, 6, 7, 8, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 8, 10, 13], [0, 1, 4, 3, 6, 10, 9, 7, 15]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 6, 7, 8, 10, 13], [0, 6, 13, 8, 2, 9, 5, 12, 4]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 13], [0, 3, 4, 5, 6, 7, 8, 10, 13]⟩
]

/-- Group `3` of `modelsShard3_c51`: entries `2411` to `2414` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g3 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 8, 10, 13], [0, 11, 13, 8, 2, 9, 5, 12, 4]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 8, 10, 13], [0, 8, 13, 11, 2, 12, 7, 9, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 9, 10, 13], [0, 1, 2, 3, 4, 7, 9, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 9, 10, 13], [0, 1, 5, 4, 3, 10, 8, 7, 15]⟩
]

/-- Group `4` of `modelsShard3_c51`: entries `2415` to `2418` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g4 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 9, 10, 13], [0, 6, 11, 13, 8, 9, 7, 12, 4]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 9, 10, 13], [0, 1, 3, 4, 6, 7, 9, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 9, 10, 13], [0, 1, 5, 4, 6, 10, 8, 7, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 9, 10, 13], [0, 6, 11, 13, 2, 9, 7, 12, 4]⟩
]

/-- Group `5` of `modelsShard3_c51`: entries `2419` to `2422` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 9, 10, 13], [0, 3, 4, 5, 6, 7, 9, 10, 13]⟩,
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 9, 10, 13], [0, 11, 13, 8, 2, 9, 7, 12, 4]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 9, 10, 13], [0, 8, 13, 11, 2, 12, 5, 9, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 8, 9, 10, 13], [0, 1, 2, 3, 4, 8, 9, 10, 13]⟩
]

/-- Group `6` of `modelsShard3_c51`: entries `2423` to `2426` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 8, 9, 10, 13], [0, 1, 3, 4, 6, 8, 9, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 8, 9, 10, 13], [0, 1, 5, 4, 6, 9, 8, 7, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 8, 9, 10, 13], [0, 6, 11, 13, 2, 5, 7, 12, 4]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 8, 9, 10, 13], [0, 3, 4, 5, 6, 8, 9, 10, 13]⟩
]

/-- Group `7` of `modelsShard3_c51`: entries `2427` to `2430` of `enumMode1Models` (`4` models). -/
def modelsShard3_c51_g7 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 8, 9, 10, 13], [0, 11, 13, 8, 2, 5, 7, 12, 4]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 8, 9, 10, 13], [0, 8, 13, 11, 2, 7, 5, 9, 14]⟩,
  ⟨9, 0, 0, [0, 1, 4, 6, 7, 8, 9, 10, 13], [0, 1, 4, 6, 7, 8, 9, 10, 13]⟩,
  ⟨9, 0, 0, [0, 2, 4, 6, 7, 8, 9, 10, 13], [0, 1, 4, 6, 10, 9, 8, 7, 15]⟩
]

/-- Chunk `51` of `modelsShard3`: entries `2399` to `2430` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c51_g0 ++ … ++ modelsShard3_c51_g7`.
The theorem `certsShard3_c51_ok` in `Cert3/Part23.lean` checks it with `checkModelList`. -/
def modelsShard3_c51 : List ModelSpec :=
  modelsShard3_c51_g0 ++ modelsShard3_c51_g1 ++ modelsShard3_c51_g2 ++ modelsShard3_c51_g3 ++ modelsShard3_c51_g4 ++ modelsShard3_c51_g5 ++ modelsShard3_c51_g6 ++ modelsShard3_c51_g7

/-- Group `0` of `modelsShard3_c52`: entries `2431` to `2434` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g0 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 4, 6, 7, 8, 9, 10, 13], [0, 6, 13, 2, 9, 5, 7, 12, 4]⟩,
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10, 13], [0, 3, 4, 6, 7, 8, 9, 10, 13]⟩,
  ⟨9, 0, 0, [1, 3, 4, 6, 7, 8, 9, 10, 13], [0, 11, 13, 2, 9, 5, 7, 12, 4]⟩,
  ⟨9, 0, 0, [2, 3, 4, 6, 7, 8, 9, 10, 13], [0, 8, 13, 2, 12, 7, 5, 9, 14]⟩
]

/-- Group `1` of `modelsShard3_c52`: entries `2435` to `2438` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g1 : List ModelSpec := [
  ⟨9, 0, 0, [2, 4, 5, 6, 7, 8, 9, 10, 13], [0, 13, 11, 2, 12, 7, 5, 9, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 11, 13], [0, 1, 2, 3, 4, 5, 7, 11, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 7, 11, 13], [0, 1, 5, 4, 3, 6, 10, 12, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 6, 7, 11, 13], [0, 6, 11, 13, 8, 2, 9, 3, 4]⟩
]

/-- Group `2` of `modelsShard3_c52`: entries `2439` to `2442` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 8, 11, 13], [0, 1, 5, 4, 3, 6, 9, 12, 15]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 8, 11, 13], [0, 1, 5, 4, 3, 10, 9, 12, 15]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 9, 11, 13], [0, 1, 2, 3, 4, 7, 9, 11, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 9, 11, 13], [0, 1, 3, 4, 5, 7, 9, 11, 13]⟩
]

/-- Group `3` of `modelsShard3_c52`: entries `2443` to `2446` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g3 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 9, 11, 13], [0, 1, 5, 4, 3, 10, 8, 12, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 9, 11, 13], [0, 6, 11, 13, 8, 9, 7, 3, 4]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 9, 11, 13], [0, 1, 5, 4, 6, 10, 8, 12, 15]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 9, 11, 13], [0, 3, 4, 5, 6, 7, 9, 11, 13]⟩
]

/-- Group `4` of `modelsShard3_c52`: entries `2447` to `2450` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g4 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 7, 9, 11, 13], [0, 11, 13, 8, 2, 9, 7, 3, 4]⟩,
  ⟨9, 0, 0, [2, 3, 4, 5, 6, 7, 9, 11, 13], [0, 8, 13, 11, 2, 12, 5, 10, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 10, 11, 13], [0, 1, 2, 3, 4, 7, 10, 11, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 7, 10, 11, 13], [0, 1, 3, 4, 5, 7, 10, 11, 13]⟩
]

/-- Group `5` of `modelsShard3_c52`: entries `2451` to `2454` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g5 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 10, 11, 13], [0, 1, 5, 4, 3, 10, 7, 12, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 10, 11, 13], [0, 6, 11, 13, 8, 9, 12, 3, 4]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 7, 10, 11, 13], [0, 1, 3, 4, 6, 7, 10, 11, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 6, 7, 10, 11, 13], [0, 1, 5, 4, 6, 10, 7, 12, 15]⟩
]

/-- Group `6` of `modelsShard3_c52`: entries `2455` to `2458` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g6 : List ModelSpec := [
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 7, 10, 11, 13], [0, 6, 11, 13, 2, 9, 12, 3, 4]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 10, 11, 13], [0, 3, 4, 5, 6, 7, 10, 11, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 8, 10, 11, 13], [0, 1, 3, 4, 6, 8, 10, 11, 13]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 6, 8, 10, 11, 13], [0, 6, 11, 13, 2, 5, 12, 3, 4]⟩
]

/-- Group `7` of `modelsShard3_c52`: entries `2459` to `2462` of `enumMode1Models` (`4` models). -/
def modelsShard3_c52_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 3, 4, 7, 8, 10, 11, 13], [0, 1, 3, 4, 7, 8, 10, 11, 13]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 7, 8, 10, 11, 13], [0, 6, 11, 13, 9, 5, 12, 3, 4]⟩,
  ⟨9, 0, 0, [0, 2, 4, 6, 7, 8, 10, 11, 13], [0, 1, 4, 6, 10, 9, 7, 12, 15]⟩,
  ⟨9, 0, 0, [1, 2, 4, 6, 7, 8, 10, 11, 13], [0, 6, 13, 2, 9, 5, 12, 3, 4]⟩
]

/-- Chunk `52` of `modelsShard3`: entries `2431` to `2462` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c52_g0 ++ … ++ modelsShard3_c52_g7`.
The theorem `certsShard3_c52_ok` in `Cert3/Part24.lean` checks it with `checkModelList`. -/
def modelsShard3_c52 : List ModelSpec :=
  modelsShard3_c52_g0 ++ modelsShard3_c52_g1 ++ modelsShard3_c52_g2 ++ modelsShard3_c52_g3 ++ modelsShard3_c52_g4 ++ modelsShard3_c52_g5 ++ modelsShard3_c52_g6 ++ modelsShard3_c52_g7

/-- Group `0` of `modelsShard3_c53`: entries `2463` to `2466` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g0 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 6, 7, 8, 10, 11, 13], [0, 11, 13, 2, 9, 5, 12, 3, 4]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 7, 9, 10, 11, 13], [0, 1, 3, 4, 7, 9, 10, 11, 13]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 7, 9, 10, 11, 13], [0, 6, 11, 13, 9, 7, 12, 3, 4]⟩,
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 9, 10, 11, 13], [0, 3, 4, 6, 7, 9, 10, 11, 13]⟩
]

/-- Group `1` of `modelsShard3_c53`: entries `2467` to `2470` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g1 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 6, 7, 9, 10, 11, 13], [0, 11, 13, 2, 9, 7, 12, 3, 4]⟩,
  ⟨9, 0, 0, [2, 3, 4, 6, 7, 9, 10, 11, 13], [0, 8, 13, 2, 12, 5, 9, 10, 14]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 10, 12, 13], [0, 1, 2, 3, 4, 5, 10, 12, 13]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 10, 12, 13], [0, 1, 3, 4, 5, 6, 10, 12, 13]⟩
]

/-- Group `2` of `modelsShard3_c53`: entries `2471` to `2474` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g2 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 6, 10, 12, 13], [0, 1, 5, 4, 3, 6, 7, 11, 15]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 7, 10, 12, 13], [0, 1, 2, 4, 5, 7, 10, 12, 13]⟩,
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 7, 10, 12, 13], [0, 1, 5, 4, 3, 10, 7, 11, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 10, 12, 13], [0, 6, 11, 13, 8, 9, 12, 10, 4]⟩
]

/-- Group `3` of `modelsShard3_c53`: entries `2475` to `2478` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g3 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 7, 10, 12, 13], [0, 1, 4, 3, 6, 10, 7, 11, 15]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 6, 7, 10, 12, 13], [0, 6, 13, 8, 2, 9, 12, 10, 4]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 7, 10, 12, 13], [0, 3, 4, 5, 6, 7, 10, 12, 13]⟩,
  ⟨9, 0, 0, [0, 1, 2, 4, 5, 8, 10, 12, 13], [0, 1, 2, 4, 5, 8, 10, 12, 13]⟩
]

/-- Group `4` of `modelsShard3_c53`: entries `2479` to `2482` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g4 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 8, 10, 12, 13], [0, 1, 5, 4, 3, 9, 7, 11, 15]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 8, 10, 12, 13], [0, 6, 11, 13, 8, 5, 12, 10, 4]⟩,
  ⟨9, 0, 0, [0, 2, 4, 5, 6, 8, 10, 12, 13], [0, 1, 4, 3, 6, 9, 7, 11, 15]⟩,
  ⟨9, 0, 0, [0, 3, 4, 5, 6, 8, 10, 12, 13], [0, 3, 4, 5, 6, 8, 10, 12, 13]⟩
]

/-- Group `5` of `modelsShard3_c53`: entries `2483` to `2486` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g5 : List ModelSpec := [
  ⟨9, 0, 0, [1, 3, 4, 5, 6, 8, 10, 12, 13], [0, 11, 13, 8, 2, 5, 12, 10, 4]⟩,
  ⟨9, 0, 0, [1, 2, 4, 5, 7, 8, 10, 12, 13], [0, 6, 13, 8, 9, 5, 12, 10, 4]⟩,
  ⟨9, 0, 0, [0, 4, 5, 6, 7, 8, 10, 12, 13], [0, 4, 3, 6, 10, 9, 7, 11, 15]⟩,
  ⟨9, 0, 0, [1, 4, 5, 6, 7, 8, 10, 12, 13], [0, 13, 8, 2, 9, 5, 12, 10, 4]⟩
]

/-- Group `6` of `modelsShard3_c53`: entries `2487` to `2490` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g6 : List ModelSpec := [
  ⟨9, 0, 0, [0, 2, 3, 4, 5, 9, 10, 12, 13], [0, 1, 5, 4, 3, 8, 7, 11, 15]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 6, 9, 10, 12, 13], [0, 1, 3, 4, 6, 9, 10, 12, 13]⟩,
  ⟨9, 0, 0, [0, 2, 4, 6, 7, 9, 10, 12, 13], [0, 1, 4, 6, 10, 8, 7, 11, 15]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 10, 11, 12, 13], [0, 1, 2, 3, 4, 10, 11, 12, 13]⟩
]

/-- Group `7` of `modelsShard3_c53`: entries `2491` to `2494` of `enumMode1Models` (`4` models). -/
def modelsShard3_c53_g7 : List ModelSpec := [
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 14], [0, 1, 2, 3, 4, 5, 7, 10, 14]⟩,
  ⟨9, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 14], [0, 1, 3, 4, 5, 6, 7, 10, 14]⟩,
  ⟨9, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 14], [0, 6, 11, 13, 8, 9, 5, 12, 15]⟩,
  ⟨9, 0, 0, [0, 1, 2, 3, 4, 7, 9, 11, 14], [0, 1, 2, 3, 4, 7, 9, 11, 14]⟩
]

/-- Chunk `53` of `modelsShard3`: entries `2463` to `2494` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c53_g0 ++ … ++ modelsShard3_c53_g7`.
The theorem `certsShard3_c53_ok` in `Cert3/Part24.lean` checks it with `checkModelList`. -/
def modelsShard3_c53 : List ModelSpec :=
  modelsShard3_c53_g0 ++ modelsShard3_c53_g1 ++ modelsShard3_c53_g2 ++ modelsShard3_c53_g3 ++ modelsShard3_c53_g4 ++ modelsShard3_c53_g5 ++ modelsShard3_c53_g6 ++ modelsShard3_c53_g7

/-- Group `0` of `modelsShard3_c54`: entries `2495` to `2498` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g0 : List ModelSpec := [
  ⟨9, 0, 0, [0, 3, 4, 6, 7, 8, 9, 11, 14], [0, 3, 4, 6, 7, 8, 9, 11, 14]⟩,
  ⟨9, 0, 0, [0, 1, 4, 6, 8, 9, 11, 12, 14], [0, 1, 4, 6, 8, 9, 11, 12, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]⟩
]

/-- Group `1` of `modelsShard3_c54`: entries `2499` to `2502` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10]⟩
]

/-- Group `2` of `modelsShard3_c54`: entries `2503` to `2506` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g2 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 11]⟩
]

/-- Group `3` of `modelsShard3_c54`: entries `2507` to `2510` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g3 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 6, 7, 8, 9, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 5, 6, 7, 8, 9, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 4, 5, 6, 7, 8, 9, 11]⟩
]

/-- Group `4` of `modelsShard3_c54`: entries `2511` to `2514` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g4 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 3, 4, 5, 6, 7, 8, 9, 11]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 5, 4, 3, 6, 10, 9, 8, 12]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 6, 11, 13, 8, 2, 9, 5, 7, 3]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c54`: entries `2515` to `2518` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 10, 11], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11], [0, 1, 2, 3, 4, 6, 7, 8, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 10, 11], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11]⟩
]

/-- Group `6` of `modelsShard3_c54`: entries `2519` to `2522` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g6 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 10, 11], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 11], [0, 1, 3, 4, 5, 6, 7, 8, 10, 11]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11], [0, 1, 5, 4, 3, 6, 10, 9, 7, 12]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 11], [0, 6, 11, 13, 8, 2, 9, 5, 12, 3]⟩
]

/-- Group `7` of `modelsShard3_c54`: entries `2523` to `2526` of `enumMode1Models` (`4` models). -/
def modelsShard3_c54_g7 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 5, 6, 7, 9, 10, 11], [0, 1, 2, 3, 5, 6, 7, 9, 10, 11]⟩
]

/-- Chunk `54` of `modelsShard3`: entries `2495` to `2526` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c54_g0 ++ … ++ modelsShard3_c54_g7`.
The theorem `certsShard3_c54_ok` in `Cert3/Part25.lean` checks it with `checkModelList`. -/
def modelsShard3_c54 : List ModelSpec :=
  modelsShard3_c54_g0 ++ modelsShard3_c54_g1 ++ modelsShard3_c54_g2 ++ modelsShard3_c54_g3 ++ modelsShard3_c54_g4 ++ modelsShard3_c54_g5 ++ modelsShard3_c54_g6 ++ modelsShard3_c54_g7

/-- Group `0` of `modelsShard3_c55`: entries `2527` to `2530` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g0 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 9, 10, 11], [0, 1, 2, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 10, 11], [0, 1, 3, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 10, 11], [0, 1, 5, 4, 3, 6, 10, 8, 7, 12]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 10, 11], [0, 6, 11, 13, 8, 2, 9, 7, 12, 3]⟩
]

/-- Group `1` of `modelsShard3_c55`: entries `2531` to `2534` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 5, 6, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 8, 9, 10, 11], [0, 1, 2, 4, 5, 6, 8, 9, 10, 11]⟩
]

/-- Group `2` of `modelsShard3_c55`: entries `2535` to `2538` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g2 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 3, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 5, 4, 3, 6, 9, 8, 7, 12]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 6, 11, 13, 8, 2, 5, 7, 12, 3]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11]⟩
]

/-- Group `3` of `modelsShard3_c55`: entries `2539` to `2542` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g3 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 3, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 5, 4, 3, 10, 9, 8, 7, 12]⟩
]

/-- Group `4` of `modelsShard3_c55`: entries `2543` to `2546` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g4 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 6, 11, 13, 8, 9, 5, 7, 12, 3]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 10, 11], [0, 1, 3, 4, 6, 7, 8, 9, 10, 11]⟩
]

/-- Group `5` of `modelsShard3_c55`: entries `2547` to `2550` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 10, 11], [0, 1, 5, 4, 6, 10, 9, 8, 7, 12]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10, 11], [0, 6, 11, 13, 2, 9, 5, 7, 12, 3]⟩,
  ⟨10, 0, 0, [0, 1, 3, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 2, 3, 5, 6, 7, 8, 9, 10, 11], [0, 1, 5, 3, 6, 10, 9, 8, 7, 12]⟩
]

/-- Group `6` of `modelsShard3_c55`: entries `2551` to `2554` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g6 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 5, 6, 7, 8, 9, 10, 11], [0, 6, 11, 8, 2, 9, 5, 7, 12, 3]⟩,
  ⟨10, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 4, 3, 6, 10, 9, 8, 7, 12]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 13, 8, 2, 9, 5, 7, 12, 3]⟩
]

/-- Group `7` of `modelsShard3_c55`: entries `2555` to `2558` of `enumMode1Models` (`4` models). -/
def modelsShard3_c55_g7 : List ModelSpec := [
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 11, 13, 8, 2, 9, 5, 7, 12, 3]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 8, 13, 11, 2, 12, 7, 5, 9, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12]⟩
]

/-- Chunk `55` of `modelsShard3`: entries `2527` to `2558` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c55_g0 ++ … ++ modelsShard3_c55_g7`.
The theorem `certsShard3_c55_ok` in `Cert3/Part25.lean` checks it with `checkModelList`. -/
def modelsShard3_c55 : List ModelSpec :=
  modelsShard3_c55_g0 ++ modelsShard3_c55_g1 ++ modelsShard3_c55_g2 ++ modelsShard3_c55_g3 ++ modelsShard3_c55_g4 ++ modelsShard3_c55_g5 ++ modelsShard3_c55_g6 ++ modelsShard3_c55_g7

/-- Group `0` of `modelsShard3_c56`: entries `2559` to `2562` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g0 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 11, 12], [0, 1, 2, 4, 5, 6, 7, 8, 11, 12]⟩
]

/-- Group `1` of `modelsShard3_c56`: entries `2563` to `2566` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 11, 12], [0, 1, 3, 4, 5, 6, 7, 8, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 11, 12], [0, 1, 5, 4, 3, 6, 10, 9, 12, 11]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 11, 12], [0, 6, 11, 13, 8, 2, 9, 5, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 11, 12], [0, 1, 2, 3, 4, 5, 7, 9, 11, 12]⟩
]

/-- Group `2` of `modelsShard3_c56`: entries `2567` to `2570` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g2 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 11, 12], [0, 1, 2, 3, 4, 6, 7, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 9, 11, 12], [0, 1, 2, 4, 5, 6, 7, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 11, 12], [0, 1, 3, 4, 5, 6, 7, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 11, 12], [0, 1, 5, 4, 3, 6, 10, 8, 12, 11]⟩
]

/-- Group `3` of `modelsShard3_c56`: entries `2571` to `2574` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g3 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 11, 12], [0, 6, 11, 13, 8, 2, 9, 7, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 11, 12], [0, 1, 2, 3, 4, 6, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 11, 12], [0, 1, 3, 4, 5, 6, 8, 9, 11, 12]⟩
]

/-- Group `4` of `modelsShard3_c56`: entries `2575` to `2578` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g4 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 11, 12], [0, 6, 11, 13, 8, 2, 5, 7, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 7, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9, 11, 12], [0, 1, 2, 4, 5, 7, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 11, 12], [0, 1, 3, 4, 5, 7, 8, 9, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c56`: entries `2579` to `2582` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 11, 12], [0, 1, 5, 4, 3, 10, 9, 8, 12, 11]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 11, 12], [0, 6, 11, 13, 8, 9, 5, 7, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 11, 12], [0, 1, 2, 4, 6, 7, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 11, 12]⟩
]

/-- Group `6` of `modelsShard3_c56`: entries `2583` to `2586` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g6 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 11, 12], [0, 1, 5, 4, 6, 10, 9, 8, 12, 11]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 11, 12], [0, 6, 11, 13, 2, 9, 5, 7, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 4, 3, 6, 10, 9, 8, 12, 11]⟩
]

/-- Group `7` of `modelsShard3_c56`: entries `2587` to `2590` of `enumMode1Models` (`4` models). -/
def modelsShard3_c56_g7 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 8, 9, 11, 12], [0, 6, 13, 8, 2, 9, 5, 7, 3, 10]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 3, 4, 5, 6, 7, 8, 9, 11, 12]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 11, 13, 8, 2, 9, 5, 7, 3, 10]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 8, 13, 11, 2, 12, 7, 5, 10, 3]⟩
]

/-- Chunk `56` of `modelsShard3`: entries `2559` to `2590` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c56_g0 ++ … ++ modelsShard3_c56_g7`.
The theorem `certsShard3_c56_ok` in `Cert3/Part26.lean` checks it with `checkModelList`. -/
def modelsShard3_c56 : List ModelSpec :=
  modelsShard3_c56_g0 ++ modelsShard3_c56_g1 ++ modelsShard3_c56_g2 ++ modelsShard3_c56_g3 ++ modelsShard3_c56_g4 ++ modelsShard3_c56_g5 ++ modelsShard3_c56_g6 ++ modelsShard3_c56_g7

/-- Group `0` of `modelsShard3_c57`: entries `2591` to `2594` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g0 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 11, 12], [0, 1, 3, 4, 5, 6, 7, 10, 11, 12]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [0, 6, 11, 13, 8, 2, 9, 12, 3, 10]⟩
]

/-- Group `1` of `modelsShard3_c57`: entries `2595` to `2598` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 7, 8, 10, 11, 12], [0, 1, 2, 4, 5, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 8, 10, 11, 12], [0, 1, 3, 4, 5, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10, 11, 12], [0, 1, 5, 4, 3, 10, 9, 7, 12, 11]⟩
]

/-- Group `2` of `modelsShard3_c57`: entries `2599` to `2602` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g2 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 11, 12], [0, 6, 11, 13, 8, 9, 5, 12, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 7, 8, 10, 11, 12], [0, 1, 2, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 8, 10, 11, 12], [0, 1, 3, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 8, 10, 11, 12], [0, 1, 5, 4, 6, 10, 9, 7, 12, 11]⟩
]

/-- Group `3` of `modelsShard3_c57`: entries `2603` to `2606` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g3 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 8, 10, 11, 12], [0, 6, 11, 13, 2, 9, 5, 12, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 4, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 4, 3, 6, 10, 9, 7, 12, 11]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 8, 10, 11, 12], [0, 6, 13, 8, 2, 9, 5, 12, 3, 10]⟩
]

/-- Group `4` of `modelsShard3_c57`: entries `2607` to `2610` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g4 : List ModelSpec := [
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 11, 13, 8, 2, 9, 5, 12, 3, 10]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 8, 13, 11, 2, 12, 7, 9, 10, 3]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 7, 8, 9, 10, 11, 12], [0, 1, 2, 4, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard3_c57`: entries `2611` to `2614` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 7, 8, 9, 10, 11, 12], [0, 1, 3, 4, 7, 8, 9, 10, 11, 12]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 7, 8, 9, 10, 11, 12], [0, 1, 5, 4, 10, 9, 8, 7, 12, 11]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 7, 8, 9, 10, 11, 12], [0, 6, 11, 13, 9, 5, 7, 12, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 3, 5, 7, 8, 9, 10, 11, 12], [0, 1, 3, 5, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `6` of `modelsShard3_c57`: entries `2615` to `2618` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g6 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 5, 7, 8, 9, 10, 11, 12], [0, 6, 11, 8, 9, 5, 7, 12, 3, 10]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 3, 4, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 11, 13, 8, 9, 5, 7, 12, 3, 10]⟩,
  ⟨10, 0, 0, [0, 1, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 4, 6, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `7` of `modelsShard3_c57`: entries `2619` to `2622` of `enumMode1Models` (`4` models). -/
def modelsShard3_c57_g7 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 4, 6, 7, 8, 9, 10, 11, 12], [0, 6, 13, 2, 9, 5, 7, 12, 3, 10]⟩,
  ⟨10, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 3, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨10, 0, 0, [1, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 11, 13, 2, 9, 5, 7, 12, 3, 10]⟩,
  ⟨10, 0, 0, [2, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 8, 13, 2, 12, 7, 5, 9, 10, 3]⟩
]

/-- Chunk `57` of `modelsShard3`: entries `2591` to `2622` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c57_g0 ++ … ++ modelsShard3_c57_g7`.
The theorem `certsShard3_c57_ok` in `Cert3/Part26.lean` checks it with `checkModelList`. -/
def modelsShard3_c57 : List ModelSpec :=
  modelsShard3_c57_g0 ++ modelsShard3_c57_g1 ++ modelsShard3_c57_g2 ++ modelsShard3_c57_g3 ++ modelsShard3_c57_g4 ++ modelsShard3_c57_g5 ++ modelsShard3_c57_g6 ++ modelsShard3_c57_g7

/-- Group `0` of `modelsShard3_c58`: entries `2623` to `2626` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g0 : List ModelSpec := [
  ⟨10, 0, 0, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 7, 14, 10, 6, 1, 13, 4, 15, 2]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 13]⟩
]

/-- Group `1` of `modelsShard3_c58`: entries `2627` to `2630` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 13], [0, 1, 2, 4, 5, 6, 7, 8, 9, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 13], [0, 1, 3, 4, 5, 6, 7, 8, 9, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 13], [0, 1, 5, 4, 3, 6, 10, 9, 8, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 13], [0, 6, 11, 13, 8, 2, 9, 5, 7, 4]⟩
]

/-- Group `2` of `modelsShard3_c58`: entries `2631` to `2634` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g2 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 10, 13], [0, 1, 2, 3, 4, 5, 6, 8, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 13], [0, 1, 2, 3, 4, 5, 7, 8, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 10, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 13]⟩
]

/-- Group `3` of `modelsShard3_c58`: entries `2635` to `2638` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g3 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 13], [0, 1, 3, 4, 5, 6, 7, 8, 10, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 13], [0, 1, 5, 4, 3, 6, 10, 9, 7, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 13], [0, 6, 11, 13, 8, 2, 9, 5, 12, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 10, 13], [0, 1, 2, 3, 4, 5, 7, 9, 10, 13]⟩
]

/-- Group `4` of `modelsShard3_c58`: entries `2639` to `2642` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g4 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 10, 13], [0, 1, 2, 3, 4, 6, 7, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 10, 13], [0, 1, 3, 4, 5, 6, 7, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 10, 13], [0, 1, 5, 4, 3, 6, 10, 8, 7, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 10, 13], [0, 6, 11, 13, 8, 2, 9, 7, 12, 4]⟩
]

/-- Group `5` of `modelsShard3_c58`: entries `2643` to `2646` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 10, 13], [0, 1, 2, 3, 4, 5, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 13], [0, 1, 2, 3, 4, 6, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 10, 13], [0, 1, 3, 4, 5, 6, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 8, 9, 10, 13], [0, 1, 5, 4, 3, 6, 9, 8, 7, 15]⟩
]

/-- Group `6` of `modelsShard3_c58`: entries `2647` to `2650` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g6 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 10, 13], [0, 6, 11, 13, 8, 2, 5, 7, 12, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 10, 13], [0, 1, 3, 4, 5, 7, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 10, 13], [0, 1, 5, 4, 3, 10, 9, 8, 7, 15]⟩
]

/-- Group `7` of `modelsShard3_c58`: entries `2651` to `2654` of `enumMode1Models` (`4` models). -/
def modelsShard3_c58_g7 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 13], [0, 6, 11, 13, 8, 9, 5, 7, 12, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 10, 13], [0, 1, 2, 4, 6, 7, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 10, 13], [0, 1, 3, 4, 6, 7, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 10, 13], [0, 1, 5, 4, 6, 10, 9, 8, 7, 15]⟩
]

/-- Chunk `58` of `modelsShard3`: entries `2623` to `2654` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c58_g0 ++ … ++ modelsShard3_c58_g7`.
The theorem `certsShard3_c58_ok` in `Cert3/Part27.lean` checks it with `checkModelList`. -/
def modelsShard3_c58 : List ModelSpec :=
  modelsShard3_c58_g0 ++ modelsShard3_c58_g1 ++ modelsShard3_c58_g2 ++ modelsShard3_c58_g3 ++ modelsShard3_c58_g4 ++ modelsShard3_c58_g5 ++ modelsShard3_c58_g6 ++ modelsShard3_c58_g7

/-- Group `0` of `modelsShard3_c59`: entries `2655` to `2658` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g0 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10, 13], [0, 6, 11, 13, 2, 9, 5, 7, 12, 4]⟩,
  ⟨10, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 4, 5, 6, 7, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 4, 3, 6, 10, 9, 8, 7, 15]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 8, 9, 10, 13], [0, 6, 13, 8, 2, 9, 5, 7, 12, 4]⟩
]

/-- Group `1` of `modelsShard3_c59`: entries `2659` to `2662` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 3, 4, 5, 6, 7, 8, 9, 10, 13]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 11, 13, 8, 2, 9, 5, 7, 12, 4]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 8, 13, 11, 2, 12, 7, 5, 9, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 11, 13]⟩
]

/-- Group `2` of `modelsShard3_c59`: entries `2663` to `2666` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g2 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 11, 13], [0, 1, 2, 3, 4, 5, 6, 8, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 11, 13], [0, 1, 2, 3, 4, 5, 7, 8, 11, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 11, 13], [0, 1, 5, 4, 3, 6, 10, 9, 12, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 11, 13], [0, 6, 11, 13, 8, 2, 9, 5, 3, 4]⟩
]

/-- Group `3` of `modelsShard3_c59`: entries `2667` to `2670` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g3 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 11, 13], [0, 1, 2, 3, 4, 5, 7, 9, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 11, 13], [0, 1, 2, 3, 4, 6, 7, 9, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 11, 13], [0, 1, 3, 4, 5, 6, 7, 9, 11, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 11, 13], [0, 1, 5, 4, 3, 6, 10, 8, 12, 15]⟩
]

/-- Group `4` of `modelsShard3_c59`: entries `2671` to `2674` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g4 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 11, 13], [0, 6, 11, 13, 8, 2, 9, 7, 3, 4]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 11, 13], [0, 1, 3, 4, 5, 7, 8, 9, 11, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 11, 13], [0, 1, 5, 4, 3, 10, 9, 8, 12, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 11, 13], [0, 6, 11, 13, 8, 9, 5, 7, 3, 4]⟩
]

/-- Group `5` of `modelsShard3_c59`: entries `2675` to `2678` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g5 : List ModelSpec := [
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 11, 13], [0, 8, 13, 11, 2, 12, 7, 5, 10, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 11, 13], [0, 1, 2, 3, 4, 5, 7, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 10, 11, 13], [0, 1, 2, 3, 4, 6, 7, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 11, 13], [0, 1, 3, 4, 5, 6, 7, 10, 11, 13]⟩
]

/-- Group `6` of `modelsShard3_c59`: entries `2679` to `2682` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g6 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 10, 11, 13], [0, 1, 5, 4, 3, 6, 10, 7, 12, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10, 11, 13], [0, 6, 11, 13, 8, 2, 9, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 8, 10, 11, 13], [0, 1, 2, 3, 4, 6, 8, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 8, 10, 11, 13], [0, 1, 3, 4, 5, 6, 8, 10, 11, 13]⟩
]

/-- Group `7` of `modelsShard3_c59`: entries `2683` to `2686` of `enumMode1Models` (`4` models). -/
def modelsShard3_c59_g7 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 8, 10, 11, 13], [0, 6, 11, 13, 8, 2, 5, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 8, 10, 11, 13], [0, 1, 2, 3, 4, 7, 8, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 8, 10, 11, 13], [0, 1, 3, 4, 5, 7, 8, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10, 11, 13], [0, 1, 5, 4, 3, 10, 9, 7, 12, 15]⟩
]

/-- Chunk `59` of `modelsShard3`: entries `2655` to `2686` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c59_g0 ++ … ++ modelsShard3_c59_g7`.
The theorem `certsShard3_c59_ok` in `Cert3/Part27.lean` checks it with `checkModelList`. -/
def modelsShard3_c59 : List ModelSpec :=
  modelsShard3_c59_g0 ++ modelsShard3_c59_g1 ++ modelsShard3_c59_g2 ++ modelsShard3_c59_g3 ++ modelsShard3_c59_g4 ++ modelsShard3_c59_g5 ++ modelsShard3_c59_g6 ++ modelsShard3_c59_g7

/-- Group `0` of `modelsShard3_c60`: entries `2687` to `2690` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g0 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 11, 13], [0, 6, 11, 13, 8, 9, 5, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 7, 8, 10, 11, 13], [0, 1, 2, 4, 6, 7, 8, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 8, 10, 11, 13], [0, 1, 3, 4, 6, 7, 8, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 8, 10, 11, 13], [0, 1, 5, 4, 6, 10, 9, 7, 12, 15]⟩
]

/-- Group `1` of `modelsShard3_c60`: entries `2691` to `2694` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g1 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 8, 10, 11, 13], [0, 6, 11, 13, 2, 9, 5, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 2, 4, 5, 6, 7, 8, 10, 11, 13], [0, 1, 4, 3, 6, 10, 9, 7, 12, 15]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 8, 10, 11, 13], [0, 6, 13, 8, 2, 9, 5, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 3, 4, 5, 6, 7, 8, 10, 11, 13]⟩
]

/-- Group `2` of `modelsShard3_c60`: entries `2695` to `2698` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g2 : List ModelSpec := [
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 11, 13, 8, 2, 9, 5, 12, 3, 4]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 8, 13, 11, 2, 12, 7, 9, 10, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 9, 10, 11, 13], [0, 1, 2, 3, 4, 7, 9, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 9, 10, 11, 13], [0, 1, 3, 4, 5, 7, 9, 10, 11, 13]⟩
]

/-- Group `3` of `modelsShard3_c60`: entries `2699` to `2702` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g3 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 9, 10, 11, 13], [0, 1, 5, 4, 3, 10, 8, 7, 12, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 9, 10, 11, 13], [0, 6, 11, 13, 8, 9, 7, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 9, 10, 11, 13], [0, 1, 3, 4, 6, 7, 9, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 9, 10, 11, 13], [0, 1, 5, 4, 6, 10, 8, 7, 12, 15]⟩
]

/-- Group `4` of `modelsShard3_c60`: entries `2703` to `2706` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g4 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 9, 10, 11, 13], [0, 6, 11, 13, 2, 9, 7, 12, 3, 4]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 3, 4, 5, 6, 7, 9, 10, 11, 13]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 11, 13, 8, 2, 9, 7, 12, 3, 4]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 8, 13, 11, 2, 12, 5, 9, 10, 14]⟩
]

/-- Group `5` of `modelsShard3_c60`: entries `2707` to `2710` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 8, 9, 10, 11, 13], [0, 1, 3, 4, 6, 8, 9, 10, 11, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 7, 8, 9, 10, 11, 13], [0, 1, 3, 4, 7, 8, 9, 10, 11, 13]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 7, 8, 9, 10, 11, 13], [0, 6, 11, 13, 9, 5, 7, 12, 3, 4]⟩,
  ⟨10, 0, 0, [1, 2, 4, 6, 7, 8, 9, 10, 11, 13], [0, 6, 13, 2, 9, 5, 7, 12, 3, 4]⟩
]

/-- Group `6` of `modelsShard3_c60`: entries `2711` to `2714` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g6 : List ModelSpec := [
  ⟨10, 0, 0, [0, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 3, 4, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨10, 0, 0, [1, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 11, 13, 2, 9, 5, 7, 12, 3, 4]⟩,
  ⟨10, 0, 0, [2, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 8, 13, 2, 12, 7, 5, 9, 10, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 10, 12, 13]⟩
]

/-- Group `7` of `modelsShard3_c60`: entries `2715` to `2718` of `enumMode1Models` (`4` models). -/
def modelsShard3_c60_g7 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 12, 13], [0, 1, 2, 3, 4, 5, 7, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 7, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 12, 13], [0, 1, 3, 4, 5, 6, 7, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 10, 12, 13], [0, 1, 5, 4, 3, 6, 10, 7, 11, 15]⟩
]

/-- Chunk `60` of `modelsShard3`: entries `2687` to `2718` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c60_g0 ++ … ++ modelsShard3_c60_g7`.
The theorem `certsShard3_c60_ok` in `Cert3/Part28.lean` checks it with `checkModelList`. -/
def modelsShard3_c60 : List ModelSpec :=
  modelsShard3_c60_g0 ++ modelsShard3_c60_g1 ++ modelsShard3_c60_g2 ++ modelsShard3_c60_g3 ++ modelsShard3_c60_g4 ++ modelsShard3_c60_g5 ++ modelsShard3_c60_g6 ++ modelsShard3_c60_g7

/-- Group `0` of `modelsShard3_c61`: entries `2719` to `2722` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g0 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10, 12, 13], [0, 6, 11, 13, 8, 2, 9, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 8, 10, 12, 13], [0, 1, 2, 3, 4, 5, 8, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 6, 8, 10, 12, 13], [0, 1, 2, 4, 5, 6, 8, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 8, 10, 12, 13], [0, 1, 3, 4, 5, 6, 8, 10, 12, 13]⟩
]

/-- Group `1` of `modelsShard3_c61`: entries `2723` to `2726` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 8, 10, 12, 13], [0, 1, 5, 4, 3, 6, 9, 7, 11, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 8, 10, 12, 13], [0, 6, 11, 13, 8, 2, 5, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 7, 8, 10, 12, 13], [0, 1, 2, 4, 5, 7, 8, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10, 12, 13], [0, 1, 5, 4, 3, 10, 9, 7, 11, 15]⟩
]

/-- Group `2` of `modelsShard3_c61`: entries `2727` to `2730` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g2 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 12, 13], [0, 6, 11, 13, 8, 9, 5, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 4, 5, 6, 7, 8, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 4, 3, 6, 10, 9, 7, 11, 15]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 8, 10, 12, 13], [0, 6, 13, 8, 2, 9, 5, 12, 10, 4]⟩
]

/-- Group `3` of `modelsShard3_c61`: entries `2731` to `2734` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g3 : List ModelSpec := [
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 3, 4, 5, 6, 7, 8, 10, 12, 13]⟩,
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 11, 13, 8, 2, 9, 5, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 9, 10, 12, 13], [0, 1, 2, 3, 4, 6, 9, 10, 12, 13]⟩
]

/-- Group `4` of `modelsShard3_c61`: entries `2735` to `2738` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g4 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 9, 10, 12, 13], [0, 1, 3, 4, 5, 6, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 9, 10, 12, 13], [0, 1, 5, 4, 3, 6, 8, 7, 11, 15]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 5, 7, 9, 10, 12, 13], [0, 1, 2, 4, 5, 7, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 9, 10, 12, 13], [0, 1, 5, 4, 3, 10, 8, 7, 11, 15]⟩
]

/-- Group `5` of `modelsShard3_c61`: entries `2739` to `2742` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g5 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 9, 10, 12, 13], [0, 6, 11, 13, 8, 9, 7, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 7, 9, 10, 12, 13], [0, 1, 2, 4, 6, 7, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 9, 10, 12, 13], [0, 1, 3, 4, 6, 7, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 9, 10, 12, 13], [0, 1, 5, 4, 6, 10, 8, 7, 11, 15]⟩
]

/-- Group `6` of `modelsShard3_c61`: entries `2743` to `2746` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g6 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 9, 10, 12, 13], [0, 6, 11, 13, 2, 9, 7, 12, 10, 4]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 6, 7, 9, 10, 12, 13], [0, 6, 13, 8, 2, 9, 7, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 9, 10, 12, 13], [0, 3, 4, 5, 6, 7, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [2, 3, 4, 5, 6, 7, 9, 10, 12, 13], [0, 8, 13, 11, 2, 12, 5, 9, 3, 14]⟩
]

/-- Group `7` of `modelsShard3_c61`: entries `2747` to `2750` of `enumMode1Models` (`4` models). -/
def modelsShard3_c61_g7 : List ModelSpec := [
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 8, 9, 10, 12, 13], [0, 1, 5, 4, 3, 9, 8, 7, 11, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 8, 9, 10, 12, 13], [0, 6, 11, 13, 8, 5, 7, 12, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 8, 9, 10, 12, 13], [0, 1, 3, 4, 6, 8, 9, 10, 12, 13]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 3, 4, 5, 6, 8, 9, 10, 12, 13]⟩
]

/-- Chunk `61` of `modelsShard3`: entries `2719` to `2750` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c61_g0 ++ … ++ modelsShard3_c61_g7`.
The theorem `certsShard3_c61_ok` in `Cert3/Part28.lean` checks it with `checkModelList`. -/
def modelsShard3_c61 : List ModelSpec :=
  modelsShard3_c61_g0 ++ modelsShard3_c61_g1 ++ modelsShard3_c61_g2 ++ modelsShard3_c61_g3 ++ modelsShard3_c61_g4 ++ modelsShard3_c61_g5 ++ modelsShard3_c61_g6 ++ modelsShard3_c61_g7

/-- Group `0` of `modelsShard3_c62`: entries `2751` to `2754` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g0 : List ModelSpec := [
  ⟨10, 0, 0, [1, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 11, 13, 8, 2, 5, 7, 12, 10, 4]⟩,
  ⟨10, 0, 0, [1, 2, 4, 5, 7, 8, 9, 10, 12, 13], [0, 6, 13, 8, 9, 5, 7, 12, 10, 4]⟩,
  ⟨10, 0, 0, [2, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 13, 11, 2, 12, 7, 5, 9, 3, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 10, 11, 12, 13]⟩
]

/-- Group `1` of `modelsShard3_c62`: entries `2755` to `2758` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 10, 11, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 10, 11, 12, 13], [0, 1, 3, 4, 5, 6, 10, 11, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 7, 10, 11, 12, 13], [0, 1, 3, 4, 5, 7, 10, 11, 12, 13]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 7, 10, 11, 12, 13], [0, 1, 5, 4, 3, 10, 7, 12, 11, 15]⟩
]

/-- Group `2` of `modelsShard3_c62`: entries `2759` to `2762` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g2 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 10, 11, 12, 13], [0, 6, 11, 13, 8, 9, 12, 3, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 10, 11, 12, 13], [0, 1, 3, 4, 6, 7, 10, 11, 12, 13]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 3, 4, 5, 6, 7, 10, 11, 12, 13]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 8, 10, 11, 12, 13], [0, 1, 3, 4, 5, 8, 10, 11, 12, 13]⟩
]

/-- Group `3` of `modelsShard3_c62`: entries `2763` to `2766` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g3 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 8, 10, 11, 12, 13], [0, 6, 11, 13, 8, 5, 12, 3, 10, 4]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 7, 9, 10, 11, 12, 13], [0, 6, 11, 13, 9, 7, 12, 3, 10, 4]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 14], [0, 1, 2, 3, 4, 5, 6, 7, 10, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 14], [0, 1, 2, 3, 4, 5, 7, 8, 10, 14]⟩
]

/-- Group `4` of `modelsShard3_c62`: entries `2767` to `2770` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g4 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 14], [0, 1, 3, 4, 5, 6, 7, 8, 10, 14]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 14], [0, 1, 5, 4, 3, 6, 10, 9, 7, 14]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 14], [0, 6, 11, 13, 8, 2, 9, 5, 12, 15]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 14], [0, 6, 11, 13, 8, 9, 5, 7, 12, 15]⟩
]

/-- Group `5` of `modelsShard3_c62`: entries `2771` to `2774` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g5 : List ModelSpec := [
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 14], [0, 3, 4, 5, 6, 7, 8, 9, 10, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 11, 14], [0, 1, 2, 3, 4, 5, 7, 9, 11, 14]⟩,
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 11, 14], [0, 1, 2, 3, 4, 6, 7, 9, 11, 14]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 11, 14], [0, 6, 11, 13, 8, 2, 9, 7, 3, 15]⟩
]

/-- Group `6` of `modelsShard3_c62`: entries `2775` to `2778` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g6 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 11, 14], [0, 1, 2, 3, 4, 7, 8, 9, 11, 14]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 11, 14], [0, 6, 11, 13, 8, 9, 5, 7, 3, 15]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 11, 14], [0, 1, 3, 4, 6, 7, 8, 9, 11, 14]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 11, 14], [0, 1, 5, 4, 6, 10, 9, 8, 12, 14]⟩
]

/-- Group `7` of `modelsShard3_c62`: entries `2779` to `2782` of `enumMode1Models` (`4` models). -/
def modelsShard3_c62_g7 : List ModelSpec := [
  ⟨10, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 11, 14], [0, 6, 11, 13, 2, 9, 5, 7, 3, 15]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 11, 14], [0, 3, 4, 5, 6, 7, 8, 9, 11, 14]⟩,
  ⟨10, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 11, 14], [0, 6, 11, 13, 8, 9, 5, 12, 3, 15]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 11, 14], [0, 3, 4, 5, 6, 7, 8, 10, 11, 14]⟩
]

/-- Chunk `62` of `modelsShard3`: entries `2751` to `2782` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard3_c62_g0 ++ … ++ modelsShard3_c62_g7`.
The theorem `certsShard3_c62_ok` in `Cert3/Part29.lean` checks it with `checkModelList`. -/
def modelsShard3_c62 : List ModelSpec :=
  modelsShard3_c62_g0 ++ modelsShard3_c62_g1 ++ modelsShard3_c62_g2 ++ modelsShard3_c62_g3 ++ modelsShard3_c62_g4 ++ modelsShard3_c62_g5 ++ modelsShard3_c62_g6 ++ modelsShard3_c62_g7

/-- Group `0` of `modelsShard3_c63`: entries `2783` to `2786` of `enumMode1Models` (`4` models). -/
def modelsShard3_c63_g0 : List ModelSpec := [
  ⟨10, 0, 0, [0, 1, 2, 4, 6, 8, 9, 11, 12, 14], [0, 1, 2, 4, 6, 8, 9, 11, 12, 14]⟩,
  ⟨10, 0, 0, [0, 1, 3, 4, 6, 8, 9, 11, 12, 14], [0, 1, 3, 4, 6, 8, 9, 11, 12, 14]⟩,
  ⟨10, 0, 0, [0, 2, 3, 4, 6, 8, 9, 11, 12, 14], [0, 1, 5, 4, 6, 9, 8, 12, 11, 14]⟩,
  ⟨10, 0, 0, [0, 3, 4, 5, 6, 8, 9, 11, 12, 14], [0, 3, 4, 5, 6, 8, 9, 11, 12, 14]⟩
]

/-- Group `1` of `modelsShard3_c63`: entries `2787` to `2790` of `enumMode1Models` (`4` models). -/
def modelsShard3_c63_g1 : List ModelSpec := [
  ⟨10, 0, 0, [0, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 4, 3, 6, 10, 9, 8, 12, 11, 14]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]⟩
]

/-- Group `2` of `modelsShard3_c63`: entries `2791` to `2792` of `enumMode1Models` (`2` models). -/
def modelsShard3_c63_g2 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]⟩
]

/-- Chunk `63` of `modelsShard3`: entries `2783` to `2792` of `enumMode1Models` (`10` models), in the `3` groups `modelsShard3_c63_g0 ++ … ++ modelsShard3_c63_g2`.
The theorem `certsShard3_c63_ok` in `Cert3/Part29.lean` checks it with `checkModelList`. -/
def modelsShard3_c63 : List ModelSpec :=
  modelsShard3_c63_g0 ++ modelsShard3_c63_g1 ++ modelsShard3_c63_g2

/-- Shard `3` of the model list: entries `864` to `2792` of `enumMode1Models` (`1929` models),
in the `64` chunks `modelsShard3_c0 ++ … ++ modelsShard3_c63`; `certsShard3_valid` in
`Cert3.lean` proves `∃ ts, checkModelList modelsShard3 ts = true`. -/
def modelsShard3 : List ModelSpec :=
  modelsShard3_c0 ++ modelsShard3_c1 ++ modelsShard3_c2 ++ modelsShard3_c3 ++ modelsShard3_c4 ++ modelsShard3_c5 ++ modelsShard3_c6 ++ modelsShard3_c7 ++ modelsShard3_c8 ++ modelsShard3_c9 ++ modelsShard3_c10 ++ modelsShard3_c11 ++ modelsShard3_c12 ++ modelsShard3_c13 ++ modelsShard3_c14 ++ modelsShard3_c15 ++ modelsShard3_c16 ++ modelsShard3_c17 ++ modelsShard3_c18 ++ modelsShard3_c19 ++ modelsShard3_c20 ++ modelsShard3_c21 ++ modelsShard3_c22 ++ modelsShard3_c23 ++ modelsShard3_c24 ++ modelsShard3_c25 ++ modelsShard3_c26 ++ modelsShard3_c27 ++ modelsShard3_c28 ++ modelsShard3_c29 ++ modelsShard3_c30 ++ modelsShard3_c31 ++ modelsShard3_c32 ++ modelsShard3_c33 ++ modelsShard3_c34 ++ modelsShard3_c35 ++ modelsShard3_c36 ++ modelsShard3_c37 ++ modelsShard3_c38 ++ modelsShard3_c39 ++ modelsShard3_c40 ++ modelsShard3_c41 ++ modelsShard3_c42 ++ modelsShard3_c43 ++ modelsShard3_c44 ++ modelsShard3_c45 ++ modelsShard3_c46 ++ modelsShard3_c47 ++ modelsShard3_c48 ++ modelsShard3_c49 ++ modelsShard3_c50 ++ modelsShard3_c51 ++ modelsShard3_c52 ++ modelsShard3_c53 ++ modelsShard3_c54 ++ modelsShard3_c55 ++ modelsShard3_c56 ++ modelsShard3_c57 ++ modelsShard3_c58 ++ modelsShard3_c59 ++ modelsShard3_c60 ++ modelsShard3_c61 ++ modelsShard3_c62 ++ modelsShard3_c63

/-- Group `0` of `modelsShard4_c0`: entries `2793` to `2796` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g0 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11]⟩
]

/-- Group `1` of `modelsShard4_c0`: entries `2797` to `2800` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g1 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 12]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 3]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12]⟩
]

/-- Group `2` of `modelsShard4_c0`: entries `2801` to `2804` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g2 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12]⟩
]

/-- Group `3` of `modelsShard4_c0`: entries `2805` to `2808` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g3 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 5, 4, 3, 6, 10, 9, 8, 12, 11]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 6, 11, 13, 8, 2, 9, 5, 7, 3, 10]⟩
]

/-- Group `4` of `modelsShard4_c0`: entries `2809` to `2812` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g4 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard4_c0`: entries `2813` to `2816` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g5 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 5, 4, 3, 6, 10, 9, 7, 12, 11]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 6, 11, 13, 8, 2, 9, 5, 12, 3, 10]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `6` of `modelsShard4_c0`: entries `2817` to `2820` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g6 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 6, 11, 13, 8, 9, 5, 7, 12, 3, 10]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `7` of `modelsShard4_c0`: entries `2821` to `2824` of `enumMode1Models` (`4` models). -/
def modelsShard4_c0_g7 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 5, 4, 6, 10, 9, 8, 7, 12, 11]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 6, 11, 13, 2, 9, 5, 7, 12, 3, 10]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩
]

/-- Chunk `0` of `modelsShard4`: entries `2793` to `2824` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c0_g0 ++ … ++ modelsShard4_c0_g7`.
The theorem `certsShard4_c0_ok` in `Cert4/Part0.lean` checks it with `checkModelList`. -/
def modelsShard4_c0 : List ModelSpec :=
  modelsShard4_c0_g0 ++ modelsShard4_c0_g1 ++ modelsShard4_c0_g2 ++ modelsShard4_c0_g3 ++ modelsShard4_c0_g4 ++ modelsShard4_c0_g5 ++ modelsShard4_c0_g6 ++ modelsShard4_c0_g7

/-- Group `0` of `modelsShard4_c1`: entries `2825` to `2828` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g0 : List ModelSpec := [
  ⟨11, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 11, 13, 8, 2, 9, 5, 7, 12, 3, 10]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13]⟩
]

/-- Group `1` of `modelsShard4_c1`: entries `2829` to `2832` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g1 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13]⟩
]

/-- Group `2` of `modelsShard4_c1`: entries `2833` to `2836` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g2 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 4]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13]⟩
]

/-- Group `3` of `modelsShard4_c1`: entries `2837` to `2840` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g3 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13], [0, 1, 5, 4, 3, 6, 10, 9, 8, 12, 15]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 13]⟩
]

/-- Group `4` of `modelsShard4_c1`: entries `2841` to `2844` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g4 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13], [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13], [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13]⟩
]

/-- Group `5` of `modelsShard4_c1`: entries `2845` to `2848` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g5 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 1, 5, 4, 3, 6, 10, 9, 7, 12, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 6, 11, 13, 8, 2, 9, 5, 12, 3, 4]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13]⟩
]

/-- Group `6` of `modelsShard4_c1`: entries `2849` to `2852` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g6 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13], [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 1, 5, 4, 3, 6, 10, 8, 7, 12, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 6, 11, 13, 8, 2, 9, 7, 12, 3, 4]⟩
]

/-- Group `7` of `modelsShard4_c1`: entries `2853` to `2856` of `enumMode1Models` (`4` models). -/
def modelsShard4_c1_g7 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13], [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13], [0, 1, 5, 4, 3, 10, 9, 8, 7, 12, 15]⟩
]

/-- Chunk `1` of `modelsShard4`: entries `2825` to `2856` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c1_g0 ++ … ++ modelsShard4_c1_g7`.
The theorem `certsShard4_c1_ok` in `Cert4/Part0.lean` checks it with `checkModelList`. -/
def modelsShard4_c1 : List ModelSpec :=
  modelsShard4_c1_g0 ++ modelsShard4_c1_g1 ++ modelsShard4_c1_g2 ++ modelsShard4_c1_g3 ++ modelsShard4_c1_g4 ++ modelsShard4_c1_g5 ++ modelsShard4_c1_g6 ++ modelsShard4_c1_g7

/-- Group `0` of `modelsShard4_c2`: entries `2857` to `2860` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g0 : List ModelSpec := [
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13], [0, 6, 11, 13, 8, 9, 5, 7, 12, 3, 4]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 1, 5, 4, 6, 10, 9, 8, 7, 12, 15]⟩
]

/-- Group `1` of `modelsShard4_c2`: entries `2861` to `2864` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g1 : List ModelSpec := [
  ⟨11, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 6, 11, 13, 2, 9, 5, 7, 12, 3, 4]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨11, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 11, 13, 8, 2, 9, 5, 7, 12, 3, 4]⟩,
  ⟨11, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 8, 13, 11, 2, 12, 7, 5, 9, 10, 14]⟩
]

/-- Group `2` of `modelsShard4_c2`: entries `2865` to `2868` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g2 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13]⟩
]

/-- Group `3` of `modelsShard4_c2`: entries `2869` to `2872` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g3 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 3, 4, 5, 6, 7, 8, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 5, 4, 3, 6, 10, 9, 7, 11, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 6, 11, 13, 8, 2, 9, 5, 12, 10, 4]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13]⟩
]

/-- Group `4` of `modelsShard4_c2`: entries `2873` to `2876` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g4 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13], [0, 1, 2, 3, 4, 6, 7, 9, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 9, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 10, 12, 13], [0, 1, 3, 4, 5, 6, 7, 9, 10, 12, 13]⟩
]

/-- Group `5` of `modelsShard4_c2`: entries `2877` to `2880` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g5 : List ModelSpec := [
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13], [0, 1, 5, 4, 3, 6, 10, 8, 7, 11, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13], [0, 6, 11, 13, 8, 2, 9, 7, 12, 10, 4]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13]⟩
]

/-- Group `6` of `modelsShard4_c2`: entries `2881` to `2884` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g6 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 1, 5, 4, 3, 6, 9, 8, 7, 11, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 6, 11, 13, 8, 2, 5, 7, 12, 10, 4]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13]⟩
]

/-- Group `7` of `modelsShard4_c2`: entries `2885` to `2888` of `enumMode1Models` (`4` models). -/
def modelsShard4_c2_g7 : List ModelSpec := [
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 5, 4, 3, 10, 9, 8, 7, 11, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 6, 11, 13, 8, 9, 5, 7, 12, 10, 4]⟩,
  ⟨11, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 4, 3, 6, 10, 9, 8, 7, 11, 15]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]⟩
]

/-- Chunk `2` of `modelsShard4`: entries `2857` to `2888` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c2_g0 ++ … ++ modelsShard4_c2_g7`.
The theorem `certsShard4_c2_ok` in `Cert4/Part1.lean` checks it with `checkModelList`. -/
def modelsShard4_c2 : List ModelSpec :=
  modelsShard4_c2_g0 ++ modelsShard4_c2_g1 ++ modelsShard4_c2_g2 ++ modelsShard4_c2_g3 ++ modelsShard4_c2_g4 ++ modelsShard4_c2_g5 ++ modelsShard4_c2_g6 ++ modelsShard4_c2_g7

/-- Group `0` of `modelsShard4_c3`: entries `2889` to `2892` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g0 : List ModelSpec := [
  ⟨11, 0, 0, [1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 11, 13, 8, 2, 9, 5, 7, 12, 10, 4]⟩,
  ⟨11, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 8, 13, 11, 2, 12, 7, 5, 9, 3, 14]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 7, 10, 11, 12, 13]⟩
]

/-- Group `1` of `modelsShard4_c3`: entries `2893` to `2896` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g1 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 1, 3, 4, 5, 6, 7, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 1, 5, 4, 3, 6, 10, 7, 12, 11, 15]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 6, 11, 13, 8, 2, 9, 12, 3, 10, 4]⟩
]

/-- Group `2` of `modelsShard4_c3`: entries `2897` to `2900` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g2 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13], [0, 1, 5, 4, 3, 6, 9, 7, 12, 11, 15]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 13], [0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13], [0, 1, 5, 4, 3, 10, 9, 7, 12, 11, 15]⟩
]

/-- Group `3` of `modelsShard4_c3`: entries `2901` to `2904` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g3 : List ModelSpec := [
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13], [0, 6, 11, 13, 8, 9, 5, 12, 3, 10, 4]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [0, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 7, 9, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13], [0, 1, 5, 4, 3, 10, 8, 7, 12, 11, 15]⟩
]

/-- Group `4` of `modelsShard4_c3`: entries `2905` to `2908` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g4 : List ModelSpec := [
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13], [0, 6, 11, 13, 8, 9, 7, 12, 3, 10, 4]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13], [0, 1, 5, 4, 6, 10, 8, 7, 12, 11, 15]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14]⟩
]

/-- Group `5` of `modelsShard4_c3`: entries `2909` to `2912` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g5 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 14]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 15]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 14]⟩
]

/-- Group `6` of `modelsShard4_c3`: entries `2913` to `2916` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g6 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 14]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 14]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 14]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14], [0, 1, 5, 4, 3, 6, 10, 9, 8, 12, 14]⟩
]

/-- Group `7` of `modelsShard4_c3`: entries `2917` to `2920` of `enumMode1Models` (`4` models). -/
def modelsShard4_c3_g7 : List ModelSpec := [
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14], [0, 6, 11, 13, 8, 2, 9, 5, 7, 3, 15]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 14], [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 14]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 14], [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 14]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14], [0, 1, 5, 4, 3, 6, 10, 9, 7, 12, 14]⟩
]

/-- Chunk `3` of `modelsShard4`: entries `2889` to `2920` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c3_g0 ++ … ++ modelsShard4_c3_g7`.
The theorem `certsShard4_c3_ok` in `Cert4/Part1.lean` checks it with `checkModelList`. -/
def modelsShard4_c3 : List ModelSpec :=
  modelsShard4_c3_g0 ++ modelsShard4_c3_g1 ++ modelsShard4_c3_g2 ++ modelsShard4_c3_g3 ++ modelsShard4_c3_g4 ++ modelsShard4_c3_g5 ++ modelsShard4_c3_g6 ++ modelsShard4_c3_g7

/-- Group `0` of `modelsShard4_c4`: entries `2921` to `2924` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g0 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14], [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 14]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14], [0, 6, 11, 13, 8, 9, 5, 7, 12, 3, 15]⟩,
  ⟨11, 0, 0, [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 14], [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 14]⟩,
  ⟨11, 0, 0, [0, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14], [0, 1, 5, 4, 6, 10, 9, 8, 7, 12, 14]⟩
]

/-- Group `1` of `modelsShard4_c4`: entries `2925` to `2928` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g1 : List ModelSpec := [
  ⟨11, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14], [0, 6, 11, 13, 2, 9, 5, 7, 12, 3, 15]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 14]⟩,
  ⟨11, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 14]⟩
]

/-- Group `2` of `modelsShard4_c4`: entries `2929` to `2932` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g2 : List ModelSpec := [
  ⟨11, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 14], [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 14]⟩,
  ⟨11, 0, 0, [1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14], [0, 6, 11, 13, 8, 2, 5, 7, 3, 10, 15]⟩,
  ⟨11, 0, 0, [0, 1, 2, 4, 5, 7, 8, 9, 11, 12, 14], [0, 1, 2, 4, 5, 7, 8, 9, 11, 12, 14]⟩,
  ⟨11, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 14]⟩
]

/-- Group `3` of `modelsShard4_c4`: entries `2933` to `2936` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g3 : List ModelSpec := [
  ⟨11, 0, 0, [0, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 4, 3, 6, 10, 9, 8, 12, 11, 14]⟩,
  ⟨11, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12]⟩
]

/-- Group `4` of `modelsShard4_c4`: entries `2937` to `2940` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g4 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard4_c4`: entries `2941` to `2944` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g5 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 3, 10]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13]⟩
]

/-- Group `6` of `modelsShard4_c4`: entries `2945` to `2948` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g6 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13]⟩
]

/-- Group `7` of `modelsShard4_c4`: entries `2949` to `2952` of `enumMode1Models` (`4` models). -/
def modelsShard4_c4_g7 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 12, 15]⟩
]

/-- Chunk `4` of `modelsShard4`: entries `2921` to `2952` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c4_g0 ++ … ++ modelsShard4_c4_g7`.
The theorem `certsShard4_c4_ok` in `Cert4/Part2.lean` checks it with `checkModelList`. -/
def modelsShard4_c4 : List ModelSpec :=
  modelsShard4_c4_g0 ++ modelsShard4_c4_g1 ++ modelsShard4_c4_g2 ++ modelsShard4_c4_g3 ++ modelsShard4_c4_g4 ++ modelsShard4_c4_g5 ++ modelsShard4_c4_g6 ++ modelsShard4_c4_g7

/-- Group `0` of `modelsShard4_c5`: entries `2953` to `2956` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g0 : List ModelSpec := [
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 3, 4]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13]⟩
]

/-- Group `1` of `modelsShard4_c5`: entries `2957` to `2960` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g1 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]⟩
]

/-- Group `2` of `modelsShard4_c5`: entries `2961` to `2964` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g2 : List ModelSpec := [
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 11, 15]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 10, 4]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13]⟩
]

/-- Group `3` of `modelsShard4_c5`: entries `2965` to `2968` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g3 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [0, 1, 5, 4, 3, 6, 10, 9, 7, 12, 11, 15]⟩
]

/-- Group `4` of `modelsShard4_c5`: entries `2969` to `2972` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g4 : List ModelSpec := [
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [0, 6, 11, 13, 8, 2, 9, 5, 12, 3, 10, 4]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 1, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]⟩
]

/-- Group `5` of `modelsShard4_c5`: entries `2973` to `2976` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g5 : List ModelSpec := [
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 1, 5, 4, 3, 6, 10, 8, 7, 12, 11, 15]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 6, 11, 13, 8, 2, 9, 7, 12, 3, 10, 4]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], [0, 1, 5, 4, 3, 10, 9, 8, 7, 12, 11, 15]⟩
]

/-- Group `6` of `modelsShard4_c5`: entries `2977` to `2980` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g6 : List ModelSpec := [
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], [0, 6, 11, 13, 8, 9, 5, 7, 12, 3, 10, 4]⟩,
  ⟨12, 0, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 8, 13, 11, 2, 12, 7, 5, 9, 10, 3, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14]⟩
]

/-- Group `7` of `modelsShard4_c5`: entries `2981` to `2984` of `enumMode1Models` (`4` models). -/
def modelsShard4_c5_g7 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 14]⟩
]

/-- Chunk `5` of `modelsShard4`: entries `2953` to `2984` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c5_g0 ++ … ++ modelsShard4_c5_g7`.
The theorem `certsShard4_c5_ok` in `Cert4/Part2.lean` checks it with `checkModelList`. -/
def modelsShard4_c5 : List ModelSpec :=
  modelsShard4_c5_g0 ++ modelsShard4_c5_g1 ++ modelsShard4_c5_g2 ++ modelsShard4_c5_g3 ++ modelsShard4_c5_g4 ++ modelsShard4_c5_g5 ++ modelsShard4_c5_g6 ++ modelsShard4_c5_g7

/-- Group `0` of `modelsShard4_c6`: entries `2985` to `2988` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g0 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 12, 14]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 3, 15]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 14]⟩
]

/-- Group `1` of `modelsShard4_c6`: entries `2989` to `2992` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g1 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 14]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14]⟩
]

/-- Group `2` of `modelsShard4_c6`: entries `2993` to `2996` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g2 : List ModelSpec := [
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 5, 4, 3, 6, 10, 9, 8, 12, 11, 14]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 6, 11, 13, 8, 2, 9, 5, 7, 3, 10, 15]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14], [0, 6, 11, 13, 8, 9, 5, 7, 12, 3, 10, 15]⟩,
  ⟨12, 0, 0, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]⟩
]

/-- Group `3` of `modelsShard4_c6`: entries `2997` to `3000` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g3 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 14]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 15, 14]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 6, 11, 13, 8, 2, 9, 5, 7, 12, 4, 15]⟩
]

/-- Group `4` of `modelsShard4_c6`: entries `3001` to `3004` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g4 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14], [0, 1, 5, 4, 3, 6, 10, 9, 8, 12, 15, 14]⟩,
  ⟨12, 0, 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14], [0, 6, 11, 13, 8, 2, 9, 5, 7, 3, 4, 15]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14], [0, 1, 5, 4, 3, 6, 10, 9, 7, 12, 15, 14]⟩
]

/-- Group `5` of `modelsShard4_c6`: entries `3005` to `3008` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g5 : List ModelSpec := [
  ⟨12, 0, 0, [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14], [0, 6, 11, 13, 2, 9, 5, 7, 12, 3, 4, 15]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 13, 14]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14], [0, 1, 5, 4, 3, 6, 10, 8, 7, 11, 15, 14]⟩,
  ⟨12, 0, 0, [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13, 14]⟩
]

/-- Group `6` of `modelsShard4_c6`: entries `3009` to `3012` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g6 : List ModelSpec := [
  ⟨12, 0, 0, [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14], [0, 1, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14]⟩,
  ⟨12, 0, 0, [0, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14], [0, 1, 5, 4, 3, 6, 9, 8, 12, 11, 15, 14]⟩,
  ⟨12, 0, 0, [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]⟩,
  ⟨12, 0, 0, [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14], [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14]⟩
]

/-- Group `7` of `modelsShard4_c6`: entries `3013` to `3016` of `enumMode1Models` (`4` models). -/
def modelsShard4_c6_g7 : List ModelSpec := [
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13]⟩
]

/-- Chunk `6` of `modelsShard4`: entries `2985` to `3016` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c6_g0 ++ … ++ modelsShard4_c6_g7`.
The theorem `certsShard4_c6_ok` in `Cert4/Part2.lean` checks it with `checkModelList`. -/
def modelsShard4_c6 : List ModelSpec :=
  modelsShard4_c6_g0 ++ modelsShard4_c6_g1 ++ modelsShard4_c6_g2 ++ modelsShard4_c6_g3 ++ modelsShard4_c6_g4 ++ modelsShard4_c6_g5 ++ modelsShard4_c6_g6 ++ modelsShard4_c6_g7

/-- Group `0` of `modelsShard4_c7`: entries `3017` to `3020` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g0 : List ModelSpec := [
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨13, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 12, 11, 15]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14]⟩
]

/-- Group `1` of `modelsShard4_c7`: entries `3021` to `3024` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g1 : List ModelSpec := [
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14]⟩,
  ⟨13, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]⟩
]

/-- Group `2` of `modelsShard4_c7`: entries `3025` to `3028` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g2 : List ModelSpec := [
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14]⟩
]

/-- Group `3` of `modelsShard4_c7`: entries `3029` to `3032` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g3 : List ModelSpec := [
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14]⟩,
  ⟨13, 0, 0, [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]⟩
]

/-- Group `4` of `modelsShard4_c7`: entries `3033` to `3036` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g4 : List ModelSpec := [
  ⟨13, 0, 0, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14]⟩,
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]⟩,
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14]⟩
]

/-- Group `5` of `modelsShard4_c7`: entries `3037` to `3040` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g5 : List ModelSpec := [
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14]⟩,
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14]⟩,
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14]⟩,
  ⟨14, 0, 0, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14]⟩
]

/-- Group `6` of `modelsShard4_c7`: entries `3041` to `3044` of `enumMode1Models` (`4` models). -/
def modelsShard4_c7_g6 : List ModelSpec := [
  ⟨14, 0, 0, [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩,
  ⟨14, 0, 0, [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [0, 1, 5, 4, 3, 6, 10, 9, 8, 7, 12, 11, 15, 14]⟩,
  ⟨4, 0, 1, [0, 1, 2, 3], [0, 1, 10, 8]⟩,
  ⟨4, 0, 1, [0, 1, 2, 4], [0, 1, 10, 15]⟩
]

/-- Group `7` of `modelsShard4_c7`: entries `3045` to `3047` of `enumMode1Models` (`3` models). -/
def modelsShard4_c7_g7 : List ModelSpec := [
  ⟨4, 0, 1, [0, 1, 3, 4], [0, 1, 8, 15]⟩,
  ⟨4, 0, 1, [0, 2, 3, 4], [0, 1, 10, 8]⟩,
  ⟨4, 0, 1, [1, 2, 3, 4], [0, 2, 5, 6]⟩
]

/-- Chunk `7` of `modelsShard4`: entries `3017` to `3047` of `enumMode1Models` (`31` models), in the `8` groups `modelsShard4_c7_g0 ++ … ++ modelsShard4_c7_g7`.
The theorem `certsShard4_c7_ok` in `Cert4/Part3.lean` checks it with `checkModelList`. -/
def modelsShard4_c7 : List ModelSpec :=
  modelsShard4_c7_g0 ++ modelsShard4_c7_g1 ++ modelsShard4_c7_g2 ++ modelsShard4_c7_g3 ++ modelsShard4_c7_g4 ++ modelsShard4_c7_g5 ++ modelsShard4_c7_g6 ++ modelsShard4_c7_g7

/-- Chunk `8` of `modelsShard4`: entry `3048` of `enumMode1Models` (`1` model).
The theorem `certsShard4_c8_ok` in `Cert4/Part3.lean` checks it with `checkModelList`. -/
def modelsShard4_c8 : List ModelSpec := [
  ⟨4, 0, 1, [0, 1, 3, 5], [0, 1, 8, 12]⟩
]

/-- Chunk `9` of `modelsShard4`: entry `3049` of `enumMode1Models` (`1` model).
The theorem `certsShard4_c9_ok` in `Cert4/Part3.lean` checks it with `checkModelList`. -/
def modelsShard4_c9 : List ModelSpec := [
  ⟨4, 0, 1, [1, 2, 3, 5], [0, 2, 5, 11]⟩
]

/-- Group `0` of `modelsShard4_c10`: entries `3050` to `3053` of `enumMode1Models` (`4` models). -/
def modelsShard4_c10_g0 : List ModelSpec := [
  ⟨4, 0, 1, [0, 3, 4, 5], [0, 1, 10, 8]⟩,
  ⟨4, 0, 1, [1, 3, 4, 5], [0, 4, 6, 13]⟩,
  ⟨4, 0, 1, [0, 1, 2, 6], [0, 1, 10, 11]⟩,
  ⟨4, 0, 1, [0, 1, 3, 6], [0, 1, 8, 11]⟩
]

/-- Group `1` of `modelsShard4_c10`: entries `3054` to `3057` of `enumMode1Models` (`4` models). -/
def modelsShard4_c10_g1 : List ModelSpec := [
  ⟨4, 0, 1, [0, 2, 3, 6], [0, 1, 10, 13]⟩,
  ⟨4, 0, 1, [1, 2, 3, 6], [0, 2, 5, 8]⟩,
  ⟨4, 0, 1, [0, 1, 4, 6], [0, 1, 8, 13]⟩,
  ⟨4, 0, 1, [1, 2, 4, 6], [0, 2, 4, 10]⟩
]

/-- Group `2` of `modelsShard4_c10`: entries `3058` to `3061` of `enumMode1Models` (`4` models). -/
def modelsShard4_c10_g2 : List ModelSpec := [
  ⟨4, 0, 1, [0, 3, 4, 6], [0, 1, 10, 3]⟩,
  ⟨4, 0, 1, [1, 3, 4, 6], [0, 4, 6, 15]⟩,
  ⟨4, 0, 1, [2, 3, 4, 6], [0, 2, 5, 1]⟩,
  ⟨4, 0, 1, [0, 3, 5, 6], [0, 1, 8, 3]⟩
]

/-- Group `3` of `modelsShard4_c10`: entries `3062` to `3065` of `enumMode1Models` (`4` models). -/
def modelsShard4_c10_g3 : List ModelSpec := [
  ⟨4, 0, 1, [1, 3, 5, 6], [0, 4, 2, 15]⟩,
  ⟨4, 0, 1, [3, 4, 5, 6], [0, 2, 5, 7]⟩,
  ⟨4, 0, 1, [0, 1, 3, 7], [0, 1, 8, 3]⟩,
  ⟨4, 0, 1, [0, 2, 3, 7], [0, 1, 10, 7]⟩
]

/-- Chunk `10` of `modelsShard4`: entries `3050` to `3065` of `enumMode1Models` (`16` models), in the `4` groups `modelsShard4_c10_g0 ++ … ++ modelsShard4_c10_g3`.
The theorem `certsShard4_c10_ok` in `Cert4/Part4.lean` checks it with `checkModelList`. -/
def modelsShard4_c10 : List ModelSpec :=
  modelsShard4_c10_g0 ++ modelsShard4_c10_g1 ++ modelsShard4_c10_g2 ++ modelsShard4_c10_g3

/-- Group `0` of `modelsShard4_c11`: entries `3066` to `3069` of `enumMode1Models` (`4` models). -/
def modelsShard4_c11_g0 : List ModelSpec := [
  ⟨4, 0, 1, [1, 2, 3, 7], [0, 2, 5, 7]⟩,
  ⟨4, 0, 1, [0, 1, 4, 7], [0, 1, 8, 2]⟩,
  ⟨4, 0, 1, [0, 2, 4, 7], [0, 1, 8, 7]⟩,
  ⟨4, 0, 1, [1, 2, 4, 7], [0, 2, 4, 11]⟩
]

/-- Group `1` of `modelsShard4_c11`: entries `3070` to `3071` of `enumMode1Models` (`2` models). -/
def modelsShard4_c11_g1 : List ModelSpec := [
  ⟨4, 0, 1, [0, 3, 4, 7], [0, 1, 10, 2]⟩,
  ⟨4, 0, 1, [1, 3, 4, 7], [0, 4, 6, 7]⟩
]

/-- Chunk `11` of `modelsShard4`: entries `3066` to `3071` of `enumMode1Models` (`6` models), in the `2` groups `modelsShard4_c11_g0 ++ … ++ modelsShard4_c11_g1`.
The theorem `certsShard4_c11_ok` in `Cert4/Part4.lean` checks it with `checkModelList`. -/
def modelsShard4_c11 : List ModelSpec :=
  modelsShard4_c11_g0 ++ modelsShard4_c11_g1

/-- Group `0` of `modelsShard4_c12`: entries `3072` to `3075` of `enumMode1Models` (`4` models). -/
def modelsShard4_c12_g0 : List ModelSpec := [
  ⟨4, 0, 1, [2, 3, 4, 7], [0, 2, 5, 9]⟩,
  ⟨4, 0, 1, [0, 1, 5, 7], [0, 1, 10, 2]⟩,
  ⟨4, 0, 1, [0, 2, 5, 7], [0, 1, 8, 7]⟩,
  ⟨4, 0, 1, [1, 2, 5, 7], [0, 2, 7, 11]⟩
]

/-- Group `1` of `modelsShard4_c12`: entries `3076` to `3079` of `enumMode1Models` (`4` models). -/
def modelsShard4_c12_g1 : List ModelSpec := [
  ⟨4, 0, 1, [0, 3, 5, 7], [0, 1, 8, 2]⟩,
  ⟨4, 0, 1, [1, 3, 5, 7], [0, 4, 2, 3]⟩,
  ⟨4, 0, 1, [2, 3, 5, 7], [0, 2, 4, 5]⟩,
  ⟨4, 0, 1, [0, 4, 5, 7], [0, 1, 10, 11]⟩
]

/-- Group `2` of `modelsShard4_c12`: entries `3080` to `3083` of `enumMode1Models` (`4` models). -/
def modelsShard4_c12_g2 : List ModelSpec := [
  ⟨4, 0, 1, [1, 4, 5, 7], [0, 4, 3, 11]⟩,
  ⟨4, 0, 1, [2, 4, 5, 7], [0, 4, 6, 14]⟩,
  ⟨4, 0, 1, [0, 3, 6, 7], [0, 1, 2, 3]⟩,
  ⟨4, 0, 1, [1, 4, 6, 7], [0, 4, 1, 11]⟩
]

/-- Group `3` of `modelsShard4_c12`: entry `3084` of `enumMode1Models` (`1` model). -/
def modelsShard4_c12_g3 : List ModelSpec := [
  ⟨4, 0, 1, [2, 4, 6, 7], [0, 4, 1, 14]⟩
]

/-- Chunk `12` of `modelsShard4`: entries `3072` to `3084` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard4_c12_g0 ++ … ++ modelsShard4_c12_g3`.
The theorem `certsShard4_c12_ok` in `Cert4/Part4.lean` checks it with `checkModelList`. -/
def modelsShard4_c12 : List ModelSpec :=
  modelsShard4_c12_g0 ++ modelsShard4_c12_g1 ++ modelsShard4_c12_g2 ++ modelsShard4_c12_g3

/-- Group `0` of `modelsShard4_c13`: entries `3085` to `3088` of `enumMode1Models` (`4` models). -/
def modelsShard4_c13_g0 : List ModelSpec := [
  ⟨4, 0, 1, [0, 2, 3, 8], [0, 1, 10, 2]⟩,
  ⟨4, 0, 1, [0, 1, 4, 8], [0, 1, 8, 11]⟩,
  ⟨4, 0, 1, [0, 2, 4, 8], [0, 1, 8, 3]⟩,
  ⟨4, 0, 1, [1, 2, 4, 8], [0, 2, 4, 15]⟩
]

/-- Group `1` of `modelsShard4_c13`: entries `3089` to `3092` of `enumMode1Models` (`4` models). -/
def modelsShard4_c13_g1 : List ModelSpec := [
  ⟨4, 0, 1, [1, 3, 5, 8], [0, 4, 2, 12]⟩,
  ⟨4, 0, 1, [2, 3, 5, 8], [0, 2, 4, 13]⟩,
  ⟨4, 0, 1, [2, 4, 5, 8], [0, 4, 6, 3]⟩,
  ⟨4, 0, 1, [2, 4, 6, 8], [0, 4, 1, 7]⟩
]

/-- Group `2` of `modelsShard4_c13`: entries `3093` to `3096` of `enumMode1Models` (`4` models). -/
def modelsShard4_c13_g2 : List ModelSpec := [
  ⟨4, 0, 1, [2, 5, 7, 8], [0, 4, 5, 13]⟩,
  ⟨4, 0, 1, [2, 5, 7, 9], [0, 4, 5, 12]⟩,
  ⟨4, 0, 1, [3, 5, 7, 9], [0, 4, 11, 5]⟩,
  ⟨4, 0, 1, [2, 6, 7, 9], [0, 1, 9, 15]⟩
]

/-- Chunk `13` of `modelsShard4`: entries `3085` to `3096` of `enumMode1Models` (`12` models), in the `3` groups `modelsShard4_c13_g0 ++ … ++ modelsShard4_c13_g2`.
The theorem `certsShard4_c13_ok` in `Cert4/Part4.lean` checks it with `checkModelList`. -/
def modelsShard4_c13 : List ModelSpec :=
  modelsShard4_c13_g0 ++ modelsShard4_c13_g1 ++ modelsShard4_c13_g2

/-- Chunk `14` of `modelsShard4`: entries `3097` to `3099` of `enumMode1Models` (`3` models).
The theorem `certsShard4_c14_ok` in `Cert4/Part4.lean` checks it with `checkModelList`. -/
def modelsShard4_c14 : List ModelSpec := [
  ⟨4, 0, 1, [3, 6, 7, 9], [0, 2, 3, 6]⟩,
  ⟨4, 0, 1, [4, 6, 7, 9], [0, 4, 8, 13]⟩,
  ⟨4, 0, 1, [0, 4, 8, 9], [0, 1, 2, 3]⟩
]

/-- Chunk `15` of `modelsShard4`: entry `3100` of `enumMode1Models` (`1` model).
The theorem `certsShard4_c15_ok` in `Cert4/Part5.lean` checks it with `checkModelList`. -/
def modelsShard4_c15 : List ModelSpec := [
  ⟨4, 0, 1, [3, 5, 8, 9], [0, 4, 1, 14]⟩
]

/-- Group `0` of `modelsShard4_c16`: entries `3101` to `3104` of `enumMode1Models` (`4` models). -/
def modelsShard4_c16_g0 : List ModelSpec := [
  ⟨4, 0, 1, [4, 6, 8, 9], [0, 4, 2, 13]⟩,
  ⟨4, 0, 1, [5, 7, 8, 9], [0, 1, 9, 8]⟩,
  ⟨4, 0, 1, [3, 5, 7, 10], [0, 4, 11, 15]⟩,
  ⟨4, 0, 1, [4, 6, 7, 10], [0, 4, 8, 12]⟩
]

/-- Group `1` of `modelsShard4_c16`: entries `3105` to `3108` of `enumMode1Models` (`4` models). -/
def modelsShard4_c16_g1 : List ModelSpec := [
  ⟨4, 0, 1, [1, 7, 8, 10], [0, 2, 8, 6]⟩,
  ⟨4, 0, 1, [3, 5, 8, 11], [0, 4, 1, 5]⟩,
  ⟨4, 0, 1, [4, 6, 8, 11], [0, 4, 2, 6]⟩,
  ⟨4, 0, 1, [3, 7, 9, 11], [0, 2, 4, 6]⟩
]

/-- Group `2` of `modelsShard4_c16`: entries `3109` to `3112` of `enumMode1Models` (`4` models). -/
def modelsShard4_c16_g2 : List ModelSpec := [
  ⟨4, 0, 1, [0, 4, 11, 12], [0, 1, 4, 5]⟩,
  ⟨5, 0, 1, [0, 1, 2, 3, 4], [0, 1, 10, 8, 15]⟩,
  ⟨5, 0, 1, [0, 1, 2, 3, 5], [0, 1, 10, 8, 12]⟩,
  ⟨5, 0, 1, [0, 1, 3, 4, 5], [0, 1, 8, 15, 12]⟩
]

/-- Group `3` of `modelsShard4_c16`: entry `3113` of `enumMode1Models` (`1` model). -/
def modelsShard4_c16_g3 : List ModelSpec := [
  ⟨5, 0, 1, [1, 2, 3, 4, 5], [0, 2, 5, 6, 11]⟩
]

/-- Chunk `16` of `modelsShard4`: entries `3101` to `3113` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard4_c16_g0 ++ … ++ modelsShard4_c16_g3`.
The theorem `certsShard4_c16_ok` in `Cert4/Part5.lean` checks it with `checkModelList`. -/
def modelsShard4_c16 : List ModelSpec :=
  modelsShard4_c16_g0 ++ modelsShard4_c16_g1 ++ modelsShard4_c16_g2 ++ modelsShard4_c16_g3

/-- Group `0` of `modelsShard4_c17`: entries `3114` to `3117` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g0 : List ModelSpec := [
  ⟨5, 0, 1, [0, 1, 2, 3, 6], [0, 1, 10, 8, 11]⟩,
  ⟨5, 0, 1, [0, 1, 2, 4, 6], [0, 1, 10, 15, 11]⟩,
  ⟨5, 0, 1, [0, 1, 3, 4, 6], [0, 1, 8, 15, 11]⟩,
  ⟨5, 0, 1, [0, 2, 3, 4, 6], [0, 1, 10, 8, 13]⟩
]

/-- Group `1` of `modelsShard4_c17`: entries `3118` to `3121` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g1 : List ModelSpec := [
  ⟨5, 0, 1, [1, 2, 3, 4, 6], [0, 2, 5, 6, 8]⟩,
  ⟨5, 0, 1, [0, 1, 3, 5, 6], [0, 1, 8, 12, 11]⟩,
  ⟨5, 0, 1, [1, 2, 3, 5, 6], [0, 2, 5, 11, 8]⟩,
  ⟨5, 0, 1, [0, 3, 4, 5, 6], [0, 1, 10, 8, 3]⟩
]

/-- Group `2` of `modelsShard4_c17`: entries `3122` to `3125` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g2 : List ModelSpec := [
  ⟨5, 0, 1, [1, 3, 4, 5, 6], [0, 4, 6, 13, 15]⟩,
  ⟨5, 0, 1, [0, 1, 2, 3, 7], [0, 1, 10, 8, 3]⟩,
  ⟨5, 0, 1, [0, 1, 2, 4, 7], [0, 1, 10, 15, 3]⟩,
  ⟨5, 0, 1, [0, 1, 3, 4, 7], [0, 1, 8, 15, 3]⟩
]

/-- Group `3` of `modelsShard4_c17`: entries `3126` to `3129` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g3 : List ModelSpec := [
  ⟨5, 0, 1, [0, 2, 3, 4, 7], [0, 1, 10, 8, 7]⟩,
  ⟨5, 0, 1, [1, 2, 3, 4, 7], [0, 2, 5, 6, 7]⟩,
  ⟨5, 0, 1, [0, 1, 2, 5, 7], [0, 1, 10, 12, 3]⟩,
  ⟨5, 0, 1, [0, 1, 3, 5, 7], [0, 1, 8, 12, 3]⟩
]

/-- Group `4` of `modelsShard4_c17`: entries `3130` to `3133` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g4 : List ModelSpec := [
  ⟨5, 0, 1, [0, 2, 3, 5, 7], [0, 1, 10, 15, 7]⟩,
  ⟨5, 0, 1, [1, 2, 3, 5, 7], [0, 2, 5, 11, 7]⟩,
  ⟨5, 0, 1, [0, 1, 4, 5, 7], [0, 1, 8, 10, 2]⟩,
  ⟨5, 0, 1, [0, 2, 4, 5, 7], [0, 1, 8, 15, 7]⟩
]

/-- Group `5` of `modelsShard4_c17`: entries `3134` to `3137` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g5 : List ModelSpec := [
  ⟨5, 0, 1, [1, 2, 4, 5, 7], [0, 2, 4, 7, 11]⟩,
  ⟨5, 0, 1, [0, 3, 4, 5, 7], [0, 1, 10, 8, 2]⟩,
  ⟨5, 0, 1, [1, 3, 4, 5, 7], [0, 4, 6, 13, 7]⟩,
  ⟨5, 0, 1, [2, 3, 4, 5, 7], [0, 2, 5, 6, 9]⟩
]

/-- Group `6` of `modelsShard4_c17`: entries `3138` to `3141` of `enumMode1Models` (`4` models). -/
def modelsShard4_c17_g6 : List ModelSpec := [
  ⟨5, 0, 1, [0, 1, 3, 6, 7], [0, 1, 8, 11, 3]⟩,
  ⟨5, 0, 1, [0, 1, 4, 6, 7], [0, 1, 8, 13, 2]⟩,
  ⟨5, 0, 1, [0, 2, 4, 6, 7], [0, 1, 8, 13, 7]⟩,
  ⟨5, 0, 1, [1, 2, 4, 6, 7], [0, 2, 4, 10, 11]⟩
]

/-- Group `7` of `modelsShard4_c17`: entries `3142` to `3144` of `enumMode1Models` (`3` models). -/
def modelsShard4_c17_g7 : List ModelSpec := [
  ⟨5, 0, 1, [0, 3, 4, 6, 7], [0, 1, 10, 3, 2]⟩,
  ⟨5, 0, 1, [1, 3, 4, 6, 7], [0, 4, 6, 15, 7]⟩,
  ⟨5, 0, 1, [2, 3, 4, 6, 7], [0, 2, 5, 1, 9]⟩
]

/-- Chunk `17` of `modelsShard4`: entries `3114` to `3144` of `enumMode1Models` (`31` models), in the `8` groups `modelsShard4_c17_g0 ++ … ++ modelsShard4_c17_g7`.
The theorem `certsShard4_c17_ok` in `Cert4/Part5.lean` checks it with `checkModelList`. -/
def modelsShard4_c17 : List ModelSpec :=
  modelsShard4_c17_g0 ++ modelsShard4_c17_g1 ++ modelsShard4_c17_g2 ++ modelsShard4_c17_g3 ++ modelsShard4_c17_g4 ++ modelsShard4_c17_g5 ++ modelsShard4_c17_g6 ++ modelsShard4_c17_g7

/-- Group `0` of `modelsShard4_c18`: entries `3145` to `3148` of `enumMode1Models` (`4` models). -/
def modelsShard4_c18_g0 : List ModelSpec := [
  ⟨5, 0, 1, [0, 1, 5, 6, 7], [0, 1, 10, 13, 2]⟩,
  ⟨5, 0, 1, [0, 2, 5, 6, 7], [0, 1, 8, 11, 7]⟩,
  ⟨5, 0, 1, [1, 3, 5, 6, 7], [0, 4, 2, 15, 3]⟩,
  ⟨5, 0, 1, [2, 3, 5, 6, 7], [0, 2, 4, 15, 5]⟩
]

/-- Group `1` of `modelsShard4_c18`: entries `3149` to `3152` of `enumMode1Models` (`4` models). -/
def modelsShard4_c18_g1 : List ModelSpec := [
  ⟨5, 0, 1, [1, 4, 5, 6, 7], [0, 4, 3, 1, 11]⟩,
  ⟨5, 0, 1, [2, 4, 5, 6, 7], [0, 4, 6, 1, 14]⟩,
  ⟨5, 0, 1, [0, 1, 2, 4, 8], [0, 1, 10, 15, 13]⟩,
  ⟨5, 0, 1, [1, 2, 3, 5, 8], [0, 2, 5, 11, 15]⟩
]

/-- Group `2` of `modelsShard4_c18`: entries `3153` to `3156` of `enumMode1Models` (`4` models). -/
def modelsShard4_c18_g2 : List ModelSpec := [
  ⟨5, 0, 1, [0, 1, 4, 6, 8], [0, 1, 8, 13, 11]⟩,
  ⟨5, 0, 1, [0, 2, 4, 6, 8], [0, 1, 8, 13, 3]⟩,
  ⟨5, 0, 1, [1, 2, 4, 6, 8], [0, 2, 4, 10, 15]⟩,
  ⟨5, 0, 1, [1, 2, 5, 7, 8], [0, 2, 7, 11, 1]⟩
]

/-- Group `3` of `modelsShard4_c18`: entries `3157` to `3158` of `enumMode1Models` (`2` models). -/
def modelsShard4_c18_g3 : List ModelSpec := [
  ⟨5, 0, 1, [2, 3, 5, 7, 8], [0, 2, 4, 5, 13]⟩,
  ⟨5, 0, 1, [0, 3, 4, 7, 9], [0, 1, 10, 2, 7]⟩
]

/-- Chunk `18` of `modelsShard4`: entries `3145` to `3158` of `enumMode1Models` (`14` models), in the `4` groups `modelsShard4_c18_g0 ++ … ++ modelsShard4_c18_g3`.
The theorem `certsShard4_c18_ok` in `Cert4/Part6.lean` checks it with `checkModelList`. -/
def modelsShard4_c18 : List ModelSpec :=
  modelsShard4_c18_g0 ++ modelsShard4_c18_g1 ++ modelsShard4_c18_g2 ++ modelsShard4_c18_g3

/-- Group `0` of `modelsShard4_c19`: entries `3159` to `3162` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g0 : List ModelSpec := [
  ⟨5, 0, 1, [1, 2, 5, 7, 9], [0, 2, 7, 11, 13]⟩,
  ⟨5, 0, 1, [0, 3, 5, 7, 9], [0, 1, 8, 2, 7]⟩,
  ⟨5, 0, 1, [1, 3, 5, 7, 9], [0, 4, 2, 3, 13]⟩,
  ⟨5, 0, 1, [2, 3, 5, 7, 9], [0, 2, 4, 5, 12]⟩
]

/-- Group `1` of `modelsShard4_c19`: entries `3163` to `3166` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g1 : List ModelSpec := [
  ⟨5, 0, 1, [3, 4, 5, 7, 9], [0, 2, 5, 13, 9]⟩,
  ⟨5, 0, 1, [0, 3, 6, 7, 9], [0, 1, 2, 3, 7]⟩,
  ⟨5, 0, 1, [0, 4, 6, 7, 9], [0, 1, 7, 11, 2]⟩,
  ⟨5, 0, 1, [3, 4, 6, 7, 9], [0, 2, 7, 13, 9]⟩
]

/-- Group `2` of `modelsShard4_c19`: entries `3167` to `3170` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g2 : List ModelSpec := [
  ⟨5, 0, 1, [3, 5, 6, 7, 9], [0, 4, 3, 11, 5]⟩,
  ⟨5, 0, 1, [4, 5, 6, 7, 9], [0, 2, 5, 10, 3]⟩,
  ⟨5, 0, 1, [0, 1, 4, 8, 9], [0, 1, 8, 11, 3]⟩,
  ⟨5, 0, 1, [0, 3, 5, 8, 9], [0, 1, 8, 13, 7]⟩
]

/-- Group `3` of `modelsShard4_c19`: entries `3171` to `3174` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g3 : List ModelSpec := [
  ⟨5, 0, 1, [1, 3, 5, 8, 9], [0, 4, 2, 12, 13]⟩,
  ⟨5, 0, 1, [3, 4, 5, 8, 9], [0, 2, 5, 1, 9]⟩,
  ⟨5, 0, 1, [0, 4, 6, 8, 9], [0, 1, 7, 2, 3]⟩,
  ⟨5, 0, 1, [1, 4, 6, 8, 9], [0, 4, 1, 15, 7]⟩
]

/-- Group `4` of `modelsShard4_c19`: entries `3175` to `3178` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g4 : List ModelSpec := [
  ⟨5, 0, 1, [3, 4, 6, 8, 9], [0, 2, 7, 1, 9]⟩,
  ⟨5, 0, 1, [3, 5, 6, 8, 9], [0, 4, 3, 10, 5]⟩,
  ⟨5, 0, 1, [0, 5, 7, 8, 9], [0, 1, 11, 7, 13]⟩,
  ⟨5, 0, 1, [2, 5, 7, 8, 9], [0, 4, 5, 13, 12]⟩
]

/-- Group `5` of `modelsShard4_c19`: entries `3179` to `3182` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g5 : List ModelSpec := [
  ⟨5, 0, 1, [3, 5, 7, 8, 9], [0, 4, 11, 1, 14]⟩,
  ⟨5, 0, 1, [3, 6, 7, 8, 9], [0, 2, 3, 12, 6]⟩,
  ⟨5, 0, 1, [4, 6, 7, 8, 9], [0, 4, 8, 2, 13]⟩,
  ⟨5, 0, 1, [1, 2, 4, 7, 10], [0, 2, 4, 11, 5]⟩
]

/-- Group `6` of `modelsShard4_c19`: entries `3183` to `3186` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g6 : List ModelSpec := [
  ⟨5, 0, 1, [1, 3, 4, 7, 10], [0, 4, 6, 7, 14]⟩,
  ⟨5, 0, 1, [0, 3, 5, 7, 10], [0, 1, 8, 2, 11]⟩,
  ⟨5, 0, 1, [1, 3, 5, 7, 10], [0, 4, 2, 3, 5]⟩,
  ⟨5, 0, 1, [0, 4, 6, 7, 10], [0, 1, 7, 11, 13]⟩
]

/-- Group `7` of `modelsShard4_c19`: entries `3187` to `3190` of `enumMode1Models` (`4` models). -/
def modelsShard4_c19_g7 : List ModelSpec := [
  ⟨5, 0, 1, [1, 4, 6, 7, 10], [0, 4, 1, 11, 14]⟩,
  ⟨5, 0, 1, [1, 2, 7, 8, 10], [0, 2, 7, 15, 9]⟩,
  ⟨5, 0, 1, [1, 3, 7, 8, 10], [0, 4, 3, 12, 5]⟩,
  ⟨5, 0, 1, [1, 5, 7, 8, 10], [0, 2, 3, 12, 5]⟩
]

/-- Chunk `19` of `modelsShard4`: entries `3159` to `3190` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c19_g0 ++ … ++ modelsShard4_c19_g7`.
The theorem `certsShard4_c19_ok` in `Cert4/Part6.lean` checks it with `checkModelList`. -/
def modelsShard4_c19 : List ModelSpec :=
  modelsShard4_c19_g0 ++ modelsShard4_c19_g1 ++ modelsShard4_c19_g2 ++ modelsShard4_c19_g3 ++ modelsShard4_c19_g4 ++ modelsShard4_c19_g5 ++ modelsShard4_c19_g6 ++ modelsShard4_c19_g7

/-- Chunk `20` of `modelsShard4`: entries `3191` to `3194` of `enumMode1Models` (`4` models).
The theorem `certsShard4_c20_ok` in `Cert4/Part6.lean` checks it with `checkModelList`. -/
def modelsShard4_c20 : List ModelSpec := [
  ⟨5, 0, 1, [2, 5, 7, 8, 10], [0, 4, 5, 13, 3]⟩,
  ⟨5, 0, 1, [3, 5, 7, 8, 10], [0, 4, 11, 1, 15]⟩,
  ⟨5, 0, 1, [5, 6, 7, 8, 10], [0, 2, 8, 4, 13]⟩,
  ⟨5, 0, 1, [1, 7, 8, 9, 10], [0, 2, 8, 7, 6]⟩
]

/-- Chunk `21` of `modelsShard4`: entry `3195` of `enumMode1Models` (`1` model).
The theorem `certsShard4_c21_ok` in `Cert4/Part6.lean` checks it with `checkModelList`. -/
def modelsShard4_c21 : List ModelSpec := [
  ⟨5, 0, 1, [6, 7, 8, 9, 10], [0, 1, 9, 5, 15]⟩
]

/-- Group `0` of `modelsShard4_c22`: entries `3196` to `3199` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g0 : List ModelSpec := [
  ⟨5, 0, 1, [1, 2, 4, 6, 11], [0, 2, 4, 10, 1]⟩,
  ⟨5, 0, 1, [0, 3, 4, 7, 11], [0, 1, 10, 2, 4]⟩,
  ⟨5, 0, 1, [0, 3, 4, 8, 11], [0, 1, 10, 13, 4]⟩,
  ⟨5, 0, 1, [0, 3, 5, 8, 11], [0, 1, 8, 13, 4]⟩
]

/-- Group `1` of `modelsShard4_c22`: entries `3200` to `3203` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g1 : List ModelSpec := [
  ⟨5, 0, 1, [2, 3, 5, 8, 11], [0, 2, 4, 13, 11]⟩,
  ⟨5, 0, 1, [0, 4, 6, 8, 11], [0, 1, 7, 2, 4]⟩,
  ⟨5, 0, 1, [1, 4, 6, 8, 11], [0, 4, 1, 15, 10]⟩,
  ⟨5, 0, 1, [2, 4, 6, 8, 11], [0, 4, 1, 7, 2]⟩
]

/-- Group `2` of `modelsShard4_c22`: entries `3204` to `3207` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g2 : List ModelSpec := [
  ⟨5, 0, 1, [3, 5, 7, 8, 11], [0, 4, 11, 1, 5]⟩,
  ⟨5, 0, 1, [0, 3, 7, 9, 11], [0, 1, 2, 7, 4]⟩,
  ⟨5, 0, 1, [3, 5, 7, 9, 11], [0, 4, 11, 5, 14]⟩,
  ⟨5, 0, 1, [0, 1, 4, 11, 12], [0, 1, 8, 14, 6]⟩
]

/-- Group `3` of `modelsShard4_c22`: entries `3208` to `3211` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g3 : List ModelSpec := [
  ⟨5, 0, 1, [0, 4, 6, 11, 12], [0, 1, 7, 4, 5]⟩,
  ⟨6, 0, 1, [0, 1, 2, 3, 4, 5], [0, 1, 10, 8, 15, 12]⟩,
  ⟨6, 0, 1, [0, 1, 2, 3, 4, 6], [0, 1, 10, 8, 15, 11]⟩,
  ⟨6, 0, 1, [0, 1, 2, 3, 5, 6], [0, 1, 10, 8, 12, 11]⟩
]

/-- Group `4` of `modelsShard4_c22`: entries `3212` to `3215` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g4 : List ModelSpec := [
  ⟨6, 0, 1, [0, 1, 3, 4, 5, 6], [0, 1, 8, 15, 12, 11]⟩,
  ⟨6, 0, 1, [1, 2, 3, 4, 5, 6], [0, 2, 5, 6, 11, 8]⟩,
  ⟨6, 0, 1, [0, 1, 2, 3, 4, 7], [0, 1, 10, 8, 15, 3]⟩,
  ⟨6, 0, 1, [0, 1, 2, 3, 5, 7], [0, 1, 10, 8, 12, 3]⟩
]

/-- Group `5` of `modelsShard4_c22`: entries `3216` to `3219` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g5 : List ModelSpec := [
  ⟨6, 0, 1, [0, 1, 2, 4, 5, 7], [0, 1, 10, 15, 12, 3]⟩,
  ⟨6, 0, 1, [0, 1, 3, 4, 5, 7], [0, 1, 8, 15, 12, 3]⟩,
  ⟨6, 0, 1, [0, 2, 3, 4, 5, 7], [0, 1, 10, 8, 15, 7]⟩,
  ⟨6, 0, 1, [1, 2, 3, 4, 5, 7], [0, 2, 5, 6, 11, 7]⟩
]

/-- Group `6` of `modelsShard4_c22`: entries `3220` to `3223` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g6 : List ModelSpec := [
  ⟨6, 0, 1, [0, 1, 2, 3, 6, 7], [0, 1, 10, 8, 11, 3]⟩,
  ⟨6, 0, 1, [0, 1, 2, 4, 6, 7], [0, 1, 10, 15, 11, 3]⟩,
  ⟨6, 0, 1, [0, 1, 3, 4, 6, 7], [0, 1, 8, 15, 11, 3]⟩,
  ⟨6, 0, 1, [0, 2, 3, 4, 6, 7], [0, 1, 10, 8, 13, 7]⟩
]

/-- Group `7` of `modelsShard4_c22`: entries `3224` to `3227` of `enumMode1Models` (`4` models). -/
def modelsShard4_c22_g7 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 3, 4, 6, 7], [0, 2, 5, 6, 8, 7]⟩,
  ⟨6, 0, 1, [0, 1, 2, 5, 6, 7], [0, 1, 10, 12, 11, 3]⟩,
  ⟨6, 0, 1, [0, 1, 3, 5, 6, 7], [0, 1, 8, 12, 11, 3]⟩,
  ⟨6, 0, 1, [0, 2, 3, 5, 6, 7], [0, 1, 10, 15, 13, 7]⟩
]

/-- Chunk `22` of `modelsShard4`: entries `3196` to `3227` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c22_g0 ++ … ++ modelsShard4_c22_g7`.
The theorem `certsShard4_c22_ok` in `Cert4/Part7.lean` checks it with `checkModelList`. -/
def modelsShard4_c22 : List ModelSpec :=
  modelsShard4_c22_g0 ++ modelsShard4_c22_g1 ++ modelsShard4_c22_g2 ++ modelsShard4_c22_g3 ++ modelsShard4_c22_g4 ++ modelsShard4_c22_g5 ++ modelsShard4_c22_g6 ++ modelsShard4_c22_g7

/-- Group `0` of `modelsShard4_c23`: entries `3228` to `3231` of `enumMode1Models` (`4` models). -/
def modelsShard4_c23_g0 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 3, 5, 6, 7], [0, 2, 5, 11, 8, 7]⟩,
  ⟨6, 0, 1, [0, 1, 4, 5, 6, 7], [0, 1, 8, 10, 13, 2]⟩,
  ⟨6, 0, 1, [0, 2, 4, 5, 6, 7], [0, 1, 8, 15, 13, 7]⟩,
  ⟨6, 0, 1, [1, 2, 4, 5, 6, 7], [0, 2, 4, 7, 10, 11]⟩
]

/-- Group `1` of `modelsShard4_c23`: entries `3232` to `3235` of `enumMode1Models` (`4` models). -/
def modelsShard4_c23_g1 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 4, 5, 6, 7], [0, 1, 10, 8, 3, 2]⟩,
  ⟨6, 0, 1, [1, 3, 4, 5, 6, 7], [0, 4, 6, 13, 15, 7]⟩,
  ⟨6, 0, 1, [2, 3, 4, 5, 6, 7], [0, 2, 5, 6, 1, 9]⟩,
  ⟨6, 0, 1, [0, 1, 2, 4, 6, 8], [0, 1, 10, 15, 11, 13]⟩
]

/-- Group `2` of `modelsShard4_c23`: entries `3236` to `3239` of `enumMode1Models` (`4` models). -/
def modelsShard4_c23_g2 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 3, 5, 7, 8], [0, 2, 5, 11, 7, 15]⟩,
  ⟨6, 0, 1, [1, 2, 3, 5, 7, 9], [0, 2, 5, 11, 7, 3]⟩,
  ⟨6, 0, 1, [0, 3, 4, 5, 7, 9], [0, 1, 10, 8, 2, 7]⟩,
  ⟨6, 0, 1, [0, 3, 4, 6, 7, 9], [0, 1, 10, 3, 2, 7]⟩
]

/-- Group `3` of `modelsShard4_c23`: entries `3240` to `3243` of `enumMode1Models` (`4` models). -/
def modelsShard4_c23_g3 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 5, 6, 7, 9], [0, 1, 8, 3, 2, 7]⟩,
  ⟨6, 0, 1, [0, 4, 5, 6, 7, 9], [0, 1, 10, 7, 11, 2]⟩,
  ⟨6, 0, 1, [3, 4, 5, 6, 7, 9], [0, 2, 5, 7, 13, 9]⟩,
  ⟨6, 0, 1, [0, 1, 2, 4, 8, 9], [0, 1, 10, 15, 13, 2]⟩
]

/-- Group `4` of `modelsShard4_c23`: entry `3244` of `enumMode1Models` (`1` model). -/
def modelsShard4_c23_g4 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 3, 5, 8, 9], [0, 2, 5, 11, 15, 3]⟩
]

/-- Chunk `23` of `modelsShard4`: entries `3228` to `3244` of `enumMode1Models` (`17` models), in the `5` groups `modelsShard4_c23_g0 ++ … ++ modelsShard4_c23_g4`.
The theorem `certsShard4_c23_ok` in `Cert4/Part7.lean` checks it with `checkModelList`. -/
def modelsShard4_c23 : List ModelSpec :=
  modelsShard4_c23_g0 ++ modelsShard4_c23_g1 ++ modelsShard4_c23_g2 ++ modelsShard4_c23_g3 ++ modelsShard4_c23_g4

/-- Group `0` of `modelsShard4_c24`: entries `3245` to `3248` of `enumMode1Models` (`4` models). -/
def modelsShard4_c24_g0 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 4, 5, 8, 9], [0, 1, 10, 8, 13, 7]⟩,
  ⟨6, 0, 1, [0, 1, 4, 6, 8, 9], [0, 1, 8, 13, 11, 3]⟩,
  ⟨6, 0, 1, [1, 2, 4, 6, 8, 9], [0, 2, 4, 10, 15, 3]⟩,
  ⟨6, 0, 1, [0, 3, 4, 6, 8, 9], [0, 1, 10, 3, 13, 7]⟩
]

/-- Group `1` of `modelsShard4_c24`: entries `3249` to `3252` of `enumMode1Models` (`4` models). -/
def modelsShard4_c24_g1 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 5, 6, 8, 9], [0, 1, 8, 3, 13, 7]⟩,
  ⟨6, 0, 1, [3, 4, 5, 6, 8, 9], [0, 2, 5, 7, 1, 9]⟩,
  ⟨6, 0, 1, [1, 2, 5, 7, 8, 9], [0, 2, 7, 11, 1, 13]⟩,
  ⟨6, 0, 1, [0, 3, 5, 7, 8, 9], [0, 1, 8, 2, 13, 7]⟩
]

/-- Group `2` of `modelsShard4_c24`: entries `3253` to `3256` of `enumMode1Models` (`4` models). -/
def modelsShard4_c24_g2 : List ModelSpec := [
  ⟨6, 0, 1, [1, 3, 5, 7, 8, 9], [0, 4, 2, 3, 12, 13]⟩,
  ⟨6, 0, 1, [2, 3, 5, 7, 8, 9], [0, 2, 4, 5, 13, 12]⟩,
  ⟨6, 0, 1, [0, 4, 5, 7, 8, 9], [0, 1, 10, 11, 3, 2]⟩,
  ⟨6, 0, 1, [3, 4, 5, 7, 8, 9], [0, 2, 5, 13, 1, 9]⟩
]

/-- Group `3` of `modelsShard4_c24`: entries `3257` to `3260` of `enumMode1Models` (`4` models). -/
def modelsShard4_c24_g3 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 6, 7, 8, 9], [0, 1, 2, 3, 11, 7]⟩,
  ⟨6, 0, 1, [0, 4, 6, 7, 8, 9], [0, 1, 7, 11, 3, 2]⟩,
  ⟨6, 0, 1, [3, 4, 6, 7, 8, 9], [0, 2, 7, 13, 1, 9]⟩,
  ⟨6, 0, 1, [3, 5, 6, 7, 8, 9], [0, 4, 3, 11, 10, 5]⟩
]

/-- Group `4` of `modelsShard4_c24`: entries `3261` to `3264` of `enumMode1Models` (`4` models). -/
def modelsShard4_c24_g4 : List ModelSpec := [
  ⟨6, 0, 1, [4, 5, 6, 7, 8, 9], [0, 2, 5, 10, 11, 3]⟩,
  ⟨6, 0, 1, [0, 1, 2, 4, 7, 10], [0, 1, 10, 15, 3, 7]⟩,
  ⟨6, 0, 1, [0, 1, 3, 4, 7, 10], [0, 1, 8, 15, 3, 7]⟩,
  ⟨6, 0, 1, [1, 2, 3, 4, 7, 10], [0, 2, 5, 6, 7, 9]⟩
]

/-- Chunk `24` of `modelsShard4`: entries `3245` to `3264` of `enumMode1Models` (`20` models), in the `5` groups `modelsShard4_c24_g0 ++ … ++ modelsShard4_c24_g4`.
The theorem `certsShard4_c24_ok` in `Cert4/Part7.lean` checks it with `checkModelList`. -/
def modelsShard4_c24 : List ModelSpec :=
  modelsShard4_c24_g0 ++ modelsShard4_c24_g1 ++ modelsShard4_c24_g2 ++ modelsShard4_c24_g3 ++ modelsShard4_c24_g4

/-- Group `0` of `modelsShard4_c25`: entries `3265` to `3268` of `enumMode1Models` (`4` models). -/
def modelsShard4_c25_g0 : List ModelSpec := [
  ⟨6, 0, 1, [0, 1, 3, 5, 7, 10], [0, 1, 8, 12, 3, 7]⟩,
  ⟨6, 0, 1, [1, 2, 3, 5, 7, 10], [0, 2, 5, 11, 7, 9]⟩,
  ⟨6, 0, 1, [0, 3, 4, 5, 7, 10], [0, 1, 10, 8, 2, 11]⟩,
  ⟨6, 0, 1, [1, 3, 4, 5, 7, 10], [0, 4, 6, 13, 7, 14]⟩
]

/-- Group `1` of `modelsShard4_c25`: entries `3269` to `3272` of `enumMode1Models` (`4` models). -/
def modelsShard4_c25_g1 : List ModelSpec := [
  ⟨6, 0, 1, [0, 1, 4, 6, 7, 10], [0, 1, 8, 13, 2, 7]⟩,
  ⟨6, 0, 1, [1, 2, 4, 6, 7, 10], [0, 2, 4, 10, 11, 5]⟩,
  ⟨6, 0, 1, [0, 3, 4, 6, 7, 10], [0, 1, 10, 3, 2, 11]⟩,
  ⟨6, 0, 1, [1, 3, 4, 6, 7, 10], [0, 4, 6, 15, 7, 14]⟩
]

/-- Group `2` of `modelsShard4_c25`: entries `3273` to `3276` of `enumMode1Models` (`4` models). -/
def modelsShard4_c25_g2 : List ModelSpec := [
  ⟨6, 0, 1, [2, 3, 4, 6, 7, 10], [0, 2, 5, 1, 9, 13]⟩,
  ⟨6, 0, 1, [0, 3, 5, 6, 7, 10], [0, 1, 8, 3, 2, 11]⟩,
  ⟨6, 0, 1, [3, 4, 5, 6, 7, 10], [0, 2, 5, 7, 13, 8]⟩,
  ⟨6, 0, 1, [1, 2, 3, 7, 8, 10], [0, 2, 5, 7, 15, 9]⟩
]

/-- Group `3` of `modelsShard4_c25`: entries `3277` to `3280` of `enumMode1Models` (`4` models). -/
def modelsShard4_c25_g3 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 5, 7, 8, 10], [0, 2, 7, 11, 1, 5]⟩,
  ⟨6, 0, 1, [0, 3, 5, 7, 8, 10], [0, 1, 8, 2, 13, 11]⟩,
  ⟨6, 0, 1, [1, 3, 5, 7, 8, 10], [0, 4, 2, 3, 12, 5]⟩,
  ⟨6, 0, 1, [2, 3, 5, 7, 8, 10], [0, 2, 4, 5, 13, 3]⟩
]

/-- Group `4` of `modelsShard4_c25`: entries `3281` to `3284` of `enumMode1Models` (`4` models). -/
def modelsShard4_c25_g4 : List ModelSpec := [
  ⟨6, 0, 1, [0, 5, 6, 7, 8, 10], [0, 1, 2, 13, 7, 3]⟩,
  ⟨6, 0, 1, [3, 5, 6, 7, 8, 10], [0, 4, 3, 11, 10, 15]⟩,
  ⟨6, 0, 1, [4, 5, 6, 7, 8, 10], [0, 2, 5, 10, 11, 15]⟩,
  ⟨6, 0, 1, [1, 2, 7, 8, 9, 10], [0, 2, 7, 15, 3, 9]⟩
]

/-- Group `5` of `modelsShard4_c25`: entry `3285` of `enumMode1Models` (`1` model). -/
def modelsShard4_c25_g5 : List ModelSpec := [
  ⟨6, 0, 1, [1, 3, 7, 8, 9, 10], [0, 4, 3, 12, 13, 5]⟩
]

/-- Chunk `25` of `modelsShard4`: entries `3265` to `3285` of `enumMode1Models` (`21` models), in the `6` groups `modelsShard4_c25_g0 ++ … ++ modelsShard4_c25_g5`.
The theorem `certsShard4_c25_ok` in `Cert4/Part8.lean` checks it with `checkModelList`. -/
def modelsShard4_c25 : List ModelSpec :=
  modelsShard4_c25_g0 ++ modelsShard4_c25_g1 ++ modelsShard4_c25_g2 ++ modelsShard4_c25_g3 ++ modelsShard4_c25_g4 ++ modelsShard4_c25_g5

/-- Group `0` of `modelsShard4_c26`: entries `3286` to `3289` of `enumMode1Models` (`4` models). -/
def modelsShard4_c26_g0 : List ModelSpec := [
  ⟨6, 0, 1, [2, 3, 7, 8, 9, 10], [0, 2, 5, 13, 12, 3]⟩,
  ⟨6, 0, 1, [3, 5, 7, 8, 9, 10], [0, 4, 11, 1, 14, 15]⟩,
  ⟨6, 0, 1, [0, 6, 7, 8, 9, 10], [0, 2, 3, 11, 7, 13]⟩,
  ⟨6, 0, 1, [3, 6, 7, 8, 9, 10], [0, 2, 3, 12, 6, 10]⟩
]

/-- Group `1` of `modelsShard4_c26`: entries `3290` to `3293` of `enumMode1Models` (`4` models). -/
def modelsShard4_c26_g1 : List ModelSpec := [
  ⟨6, 0, 1, [4, 6, 7, 8, 9, 10], [0, 4, 8, 2, 13, 12]⟩,
  ⟨6, 0, 1, [0, 1, 2, 4, 6, 11], [0, 1, 10, 15, 11, 9]⟩,
  ⟨6, 0, 1, [0, 3, 4, 5, 7, 11], [0, 1, 10, 8, 2, 4]⟩,
  ⟨6, 0, 1, [0, 3, 4, 6, 7, 11], [0, 1, 10, 3, 2, 4]⟩
]

/-- Group `2` of `modelsShard4_c26`: entries `3294` to `3297` of `enumMode1Models` (`4` models). -/
def modelsShard4_c26_g2 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 3, 5, 8, 11], [0, 2, 5, 11, 15, 1]⟩,
  ⟨6, 0, 1, [0, 3, 4, 5, 8, 11], [0, 1, 10, 8, 13, 4]⟩,
  ⟨6, 0, 1, [0, 1, 4, 6, 8, 11], [0, 1, 8, 13, 11, 14]⟩,
  ⟨6, 0, 1, [0, 2, 4, 6, 8, 11], [0, 1, 8, 13, 3, 6]⟩
]

/-- Group `3` of `modelsShard4_c26`: entries `3298` to `3301` of `enumMode1Models` (`4` models). -/
def modelsShard4_c26_g3 : List ModelSpec := [
  ⟨6, 0, 1, [1, 2, 4, 6, 8, 11], [0, 2, 4, 10, 15, 1]⟩,
  ⟨6, 0, 1, [0, 3, 4, 6, 8, 11], [0, 1, 10, 3, 13, 4]⟩,
  ⟨6, 0, 1, [0, 4, 5, 6, 8, 11], [0, 1, 10, 7, 3, 5]⟩,
  ⟨6, 0, 1, [3, 4, 5, 6, 8, 11], [0, 2, 5, 7, 1, 4]⟩
]

/-- Group `4` of `modelsShard4_c26`: entries `3302` to `3305` of `enumMode1Models` (`4` models). -/
def modelsShard4_c26_g4 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 4, 7, 8, 11], [0, 1, 10, 2, 13, 4]⟩,
  ⟨6, 0, 1, [0, 3, 5, 7, 8, 11], [0, 1, 8, 2, 13, 4]⟩,
  ⟨6, 0, 1, [1, 3, 5, 7, 8, 11], [0, 4, 2, 3, 12, 10]⟩,
  ⟨6, 0, 1, [2, 3, 5, 7, 8, 11], [0, 2, 4, 5, 13, 11]⟩
]

/-- Group `5` of `modelsShard4_c26`: entries `3306` to `3308` of `enumMode1Models` (`3` models). -/
def modelsShard4_c26_g5 : List ModelSpec := [
  ⟨6, 0, 1, [0, 4, 5, 7, 8, 11], [0, 1, 10, 11, 3, 5]⟩,
  ⟨6, 0, 1, [3, 4, 5, 7, 8, 11], [0, 2, 5, 13, 1, 4]⟩,
  ⟨6, 0, 1, [0, 3, 6, 7, 8, 11], [0, 1, 2, 3, 11, 5]⟩
]

/-- Chunk `26` of `modelsShard4`: entries `3286` to `3308` of `enumMode1Models` (`23` models), in the `6` groups `modelsShard4_c26_g0 ++ … ++ modelsShard4_c26_g5`.
The theorem `certsShard4_c26_ok` in `Cert4/Part8.lean` checks it with `checkModelList`. -/
def modelsShard4_c26 : List ModelSpec :=
  modelsShard4_c26_g0 ++ modelsShard4_c26_g1 ++ modelsShard4_c26_g2 ++ modelsShard4_c26_g3 ++ modelsShard4_c26_g4 ++ modelsShard4_c26_g5

/-- Group `0` of `modelsShard4_c27`: entries `3309` to `3312` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g0 : List ModelSpec := [
  ⟨6, 0, 1, [0, 4, 6, 7, 8, 11], [0, 1, 7, 11, 3, 5]⟩,
  ⟨6, 0, 1, [3, 5, 6, 7, 8, 11], [0, 4, 3, 11, 10, 14]⟩,
  ⟨6, 0, 1, [4, 5, 6, 7, 8, 11], [0, 2, 5, 10, 11, 14]⟩,
  ⟨6, 0, 1, [1, 2, 3, 7, 9, 11], [0, 2, 5, 7, 3, 1]⟩
]

/-- Group `1` of `modelsShard4_c27`: entries `3313` to `3316` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g1 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 4, 7, 9, 11], [0, 1, 10, 2, 7, 4]⟩,
  ⟨6, 0, 1, [0, 3, 5, 7, 9, 11], [0, 1, 8, 2, 7, 4]⟩,
  ⟨6, 0, 1, [1, 3, 5, 7, 9, 11], [0, 4, 2, 3, 13, 10]⟩,
  ⟨6, 0, 1, [2, 3, 5, 7, 9, 11], [0, 2, 4, 5, 12, 11]⟩
]

/-- Group `2` of `modelsShard4_c27`: entries `3317` to `3320` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g2 : List ModelSpec := [
  ⟨6, 0, 1, [3, 4, 5, 7, 9, 11], [0, 2, 5, 13, 9, 4]⟩,
  ⟨6, 0, 1, [3, 4, 6, 7, 9, 11], [0, 2, 7, 13, 9, 4]⟩,
  ⟨6, 0, 1, [0, 3, 4, 8, 9, 11], [0, 1, 10, 13, 7, 4]⟩,
  ⟨6, 0, 1, [3, 4, 5, 8, 9, 11], [0, 2, 5, 1, 9, 4]⟩
]

/-- Group `3` of `modelsShard4_c27`: entries `3321` to `3324` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g3 : List ModelSpec := [
  ⟨6, 0, 1, [0, 4, 6, 8, 9, 11], [0, 1, 7, 2, 3, 4]⟩,
  ⟨6, 0, 1, [1, 4, 6, 8, 9, 11], [0, 4, 1, 15, 7, 10]⟩,
  ⟨6, 0, 1, [3, 4, 6, 8, 9, 11], [0, 2, 7, 1, 9, 4]⟩,
  ⟨6, 0, 1, [3, 5, 7, 8, 9, 11], [0, 4, 11, 1, 14, 5]⟩
]

/-- Group `4` of `modelsShard4_c27`: entries `3325` to `3328` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g4 : List ModelSpec := [
  ⟨6, 0, 1, [4, 6, 7, 8, 9, 11], [0, 4, 8, 2, 13, 6]⟩,
  ⟨6, 0, 1, [0, 3, 5, 8, 10, 11], [0, 1, 8, 13, 11, 4]⟩,
  ⟨6, 0, 1, [1, 3, 5, 8, 10, 11], [0, 4, 2, 12, 5, 10]⟩,
  ⟨6, 0, 1, [3, 5, 7, 8, 10, 11], [0, 4, 11, 1, 15, 5]⟩
]

/-- Group `5` of `modelsShard4_c27`: entries `3329` to `3332` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g5 : List ModelSpec := [
  ⟨6, 0, 1, [4, 6, 7, 8, 10, 11], [0, 4, 8, 2, 12, 6]⟩,
  ⟨6, 0, 1, [3, 5, 7, 9, 10, 11], [0, 4, 11, 5, 15, 14]⟩,
  ⟨6, 0, 1, [3, 5, 8, 9, 10, 11], [0, 4, 1, 14, 15, 5]⟩,
  ⟨6, 0, 1, [0, 1, 2, 4, 11, 12], [0, 1, 10, 15, 9, 6]⟩
]

/-- Group `6` of `modelsShard4_c27`: entries `3333` to `3336` of `enumMode1Models` (`4` models). -/
def modelsShard4_c27_g6 : List ModelSpec := [
  ⟨6, 0, 1, [0, 3, 4, 5, 11, 12], [0, 1, 10, 8, 4, 14]⟩,
  ⟨6, 0, 1, [0, 1, 4, 6, 11, 12], [0, 1, 8, 13, 14, 6]⟩,
  ⟨6, 0, 1, [0, 3, 4, 6, 11, 12], [0, 1, 10, 3, 4, 14]⟩,
  ⟨6, 0, 1, [0, 4, 5, 7, 11, 12], [0, 1, 10, 11, 5, 4]⟩
]

/-- Chunk `27` of `modelsShard4`: entries `3309` to `3336` of `enumMode1Models` (`28` models), in the `7` groups `modelsShard4_c27_g0 ++ … ++ modelsShard4_c27_g6`.
The theorem `certsShard4_c27_ok` in `Cert4/Part8.lean` checks it with `checkModelList`. -/
def modelsShard4_c27 : List ModelSpec :=
  modelsShard4_c27_g0 ++ modelsShard4_c27_g1 ++ modelsShard4_c27_g2 ++ modelsShard4_c27_g3 ++ modelsShard4_c27_g4 ++ modelsShard4_c27_g5 ++ modelsShard4_c27_g6

/-- Group `0` of `modelsShard4_c28`: entries `3337` to `3340` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g0 : List ModelSpec := [
  ⟨6, 0, 1, [0, 4, 6, 7, 11, 12], [0, 1, 7, 11, 5, 4]⟩,
  ⟨6, 0, 1, [0, 4, 5, 8, 11, 12], [0, 1, 10, 3, 5, 4]⟩,
  ⟨6, 0, 1, [0, 4, 6, 8, 11, 12], [0, 1, 7, 2, 4, 5]⟩,
  ⟨6, 0, 1, [0, 4, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5]⟩
]

/-- Group `1` of `modelsShard4_c28`: entries `3341` to `3344` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g1 : List ModelSpec := [
  ⟨6, 0, 1, [4, 6, 8, 9, 11, 12], [0, 4, 2, 13, 6, 9]⟩,
  ⟨7, 0, 1, [0, 1, 2, 3, 4, 5, 6], [0, 1, 10, 8, 15, 12, 11]⟩,
  ⟨7, 0, 1, [0, 1, 2, 3, 4, 5, 7], [0, 1, 10, 8, 15, 12, 3]⟩,
  ⟨7, 0, 1, [0, 1, 2, 3, 4, 6, 7], [0, 1, 10, 8, 15, 11, 3]⟩
]

/-- Group `2` of `modelsShard4_c28`: entries `3345` to `3348` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g2 : List ModelSpec := [
  ⟨7, 0, 1, [0, 1, 2, 3, 5, 6, 7], [0, 1, 10, 8, 12, 11, 3]⟩,
  ⟨7, 0, 1, [0, 1, 2, 4, 5, 6, 7], [0, 1, 10, 15, 12, 11, 3]⟩,
  ⟨7, 0, 1, [0, 1, 3, 4, 5, 6, 7], [0, 1, 8, 15, 12, 11, 3]⟩,
  ⟨7, 0, 1, [0, 2, 3, 4, 5, 6, 7], [0, 1, 10, 8, 15, 13, 7]⟩
]

/-- Group `3` of `modelsShard4_c28`: entries `3349` to `3352` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g3 : List ModelSpec := [
  ⟨7, 0, 1, [1, 2, 3, 4, 5, 6, 7], [0, 2, 5, 6, 11, 8, 7]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 6, 7, 9], [0, 1, 10, 8, 3, 2, 7]⟩,
  ⟨7, 0, 1, [0, 1, 2, 4, 6, 8, 9], [0, 1, 10, 15, 11, 13, 2]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 6, 8, 9], [0, 1, 10, 8, 3, 13, 7]⟩
]

/-- Group `4` of `modelsShard4_c28`: entries `3353` to `3356` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g4 : List ModelSpec := [
  ⟨7, 0, 1, [1, 2, 3, 5, 7, 8, 9], [0, 2, 5, 11, 7, 15, 3]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 7, 8, 9], [0, 1, 10, 8, 2, 13, 7]⟩,
  ⟨7, 0, 1, [0, 3, 4, 6, 7, 8, 9], [0, 1, 10, 3, 2, 13, 7]⟩,
  ⟨7, 0, 1, [0, 3, 5, 6, 7, 8, 9], [0, 1, 8, 3, 2, 13, 7]⟩
]

/-- Group `5` of `modelsShard4_c28`: entries `3357` to `3360` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g5 : List ModelSpec := [
  ⟨7, 0, 1, [0, 4, 5, 6, 7, 8, 9], [0, 1, 10, 7, 11, 3, 2]⟩,
  ⟨7, 0, 1, [3, 4, 5, 6, 7, 8, 9], [0, 2, 5, 7, 13, 1, 9]⟩,
  ⟨7, 0, 1, [0, 1, 2, 3, 4, 7, 10], [0, 1, 10, 8, 15, 3, 7]⟩,
  ⟨7, 0, 1, [0, 1, 2, 3, 5, 7, 10], [0, 1, 10, 8, 12, 3, 7]⟩
]

/-- Group `6` of `modelsShard4_c28`: entries `3361` to `3364` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g6 : List ModelSpec := [
  ⟨7, 0, 1, [0, 1, 3, 4, 5, 7, 10], [0, 1, 8, 15, 12, 3, 7]⟩,
  ⟨7, 0, 1, [1, 2, 3, 4, 5, 7, 10], [0, 2, 5, 6, 11, 7, 9]⟩,
  ⟨7, 0, 1, [0, 1, 2, 4, 6, 7, 10], [0, 1, 10, 15, 11, 3, 7]⟩,
  ⟨7, 0, 1, [0, 1, 3, 4, 6, 7, 10], [0, 1, 8, 15, 11, 3, 7]⟩
]

/-- Group `7` of `modelsShard4_c28`: entries `3365` to `3368` of `enumMode1Models` (`4` models). -/
def modelsShard4_c28_g7 : List ModelSpec := [
  ⟨7, 0, 1, [0, 2, 3, 4, 6, 7, 10], [0, 1, 10, 8, 13, 7, 2]⟩,
  ⟨7, 0, 1, [1, 2, 3, 4, 6, 7, 10], [0, 2, 5, 6, 8, 7, 9]⟩,
  ⟨7, 0, 1, [0, 1, 3, 5, 6, 7, 10], [0, 1, 8, 12, 11, 3, 7]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 6, 7, 10], [0, 1, 10, 8, 3, 2, 11]⟩
]

/-- Chunk `28` of `modelsShard4`: entries `3337` to `3368` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c28_g0 ++ … ++ modelsShard4_c28_g7`.
The theorem `certsShard4_c28_ok` in `Cert4/Part9.lean` checks it with `checkModelList`. -/
def modelsShard4_c28 : List ModelSpec :=
  modelsShard4_c28_g0 ++ modelsShard4_c28_g1 ++ modelsShard4_c28_g2 ++ modelsShard4_c28_g3 ++ modelsShard4_c28_g4 ++ modelsShard4_c28_g5 ++ modelsShard4_c28_g6 ++ modelsShard4_c28_g7

/-- Group `0` of `modelsShard4_c29`: entries `3369` to `3372` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g0 : List ModelSpec := [
  ⟨7, 0, 1, [1, 3, 4, 5, 6, 7, 10], [0, 4, 6, 13, 15, 7, 14]⟩,
  ⟨7, 0, 1, [1, 2, 3, 5, 7, 8, 10], [0, 2, 5, 11, 7, 15, 9]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 7, 8, 10], [0, 1, 10, 8, 2, 13, 11]⟩,
  ⟨7, 0, 1, [0, 3, 5, 6, 7, 8, 10], [0, 1, 8, 3, 2, 13, 11]⟩
]

/-- Group `1` of `modelsShard4_c29`: entries `3373` to `3376` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g1 : List ModelSpec := [
  ⟨7, 0, 1, [0, 4, 5, 6, 7, 8, 10], [0, 1, 10, 7, 11, 3, 13]⟩,
  ⟨7, 0, 1, [3, 4, 5, 6, 7, 8, 10], [0, 2, 5, 7, 13, 1, 8]⟩,
  ⟨7, 0, 1, [1, 2, 3, 7, 8, 9, 10], [0, 2, 5, 7, 15, 3, 9]⟩,
  ⟨7, 0, 1, [0, 3, 5, 7, 8, 9, 10], [0, 1, 8, 2, 13, 7, 11]⟩
]

/-- Group `2` of `modelsShard4_c29`: entries `3377` to `3380` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g2 : List ModelSpec := [
  ⟨7, 0, 1, [1, 3, 5, 7, 8, 9, 10], [0, 4, 2, 3, 12, 13, 5]⟩,
  ⟨7, 0, 1, [0, 3, 6, 7, 8, 9, 10], [0, 1, 2, 3, 11, 7, 13]⟩,
  ⟨7, 0, 1, [0, 4, 6, 7, 8, 9, 10], [0, 1, 7, 11, 3, 2, 13]⟩,
  ⟨7, 0, 1, [3, 4, 6, 7, 8, 9, 10], [0, 2, 7, 13, 1, 9, 8]⟩
]

/-- Group `3` of `modelsShard4_c29`: entries `3381` to `3384` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g3 : List ModelSpec := [
  ⟨7, 0, 1, [3, 5, 6, 7, 8, 9, 10], [0, 4, 3, 11, 10, 5, 15]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 6, 7, 11], [0, 1, 10, 8, 3, 2, 4]⟩,
  ⟨7, 0, 1, [0, 1, 2, 4, 6, 8, 11], [0, 1, 10, 15, 11, 13, 9]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 6, 8, 11], [0, 1, 10, 8, 3, 13, 4]⟩
]

/-- Group `4` of `modelsShard4_c29`: entries `3385` to `3388` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g4 : List ModelSpec := [
  ⟨7, 0, 1, [1, 2, 3, 5, 7, 8, 11], [0, 2, 5, 11, 7, 15, 1]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 7, 8, 11], [0, 1, 10, 8, 2, 13, 4]⟩,
  ⟨7, 0, 1, [0, 3, 4, 6, 7, 8, 11], [0, 1, 10, 3, 2, 13, 4]⟩,
  ⟨7, 0, 1, [0, 3, 5, 6, 7, 8, 11], [0, 1, 8, 3, 2, 13, 4]⟩
]

/-- Group `5` of `modelsShard4_c29`: entries `3389` to `3392` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g5 : List ModelSpec := [
  ⟨7, 0, 1, [0, 4, 5, 6, 7, 8, 11], [0, 1, 10, 7, 11, 3, 5]⟩,
  ⟨7, 0, 1, [3, 4, 5, 6, 7, 8, 11], [0, 2, 5, 7, 13, 1, 4]⟩,
  ⟨7, 0, 1, [0, 1, 2, 4, 6, 9, 11], [0, 1, 10, 15, 11, 2, 9]⟩,
  ⟨7, 0, 1, [1, 2, 3, 5, 7, 9, 11], [0, 2, 5, 11, 7, 3, 1]⟩
]

/-- Group `6` of `modelsShard4_c29`: entries `3393` to `3396` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g6 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 4, 5, 7, 9, 11], [0, 1, 10, 8, 2, 7, 4]⟩,
  ⟨7, 0, 1, [0, 3, 4, 6, 7, 9, 11], [0, 1, 10, 3, 2, 7, 4]⟩,
  ⟨7, 0, 1, [0, 3, 5, 6, 7, 9, 11], [0, 1, 8, 3, 2, 7, 4]⟩,
  ⟨7, 0, 1, [3, 4, 5, 6, 7, 9, 11], [0, 2, 5, 7, 13, 9, 4]⟩
]

/-- Group `7` of `modelsShard4_c29`: entries `3397` to `3400` of `enumMode1Models` (`4` models). -/
def modelsShard4_c29_g7 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 4, 5, 8, 9, 11], [0, 1, 10, 8, 13, 7, 4]⟩,
  ⟨7, 0, 1, [0, 1, 4, 6, 8, 9, 11], [0, 1, 8, 13, 11, 3, 14]⟩,
  ⟨7, 0, 1, [0, 2, 4, 6, 8, 9, 11], [0, 1, 8, 13, 3, 11, 6]⟩,
  ⟨7, 0, 1, [1, 2, 4, 6, 8, 9, 11], [0, 2, 4, 10, 15, 3, 1]⟩
]

/-- Chunk `29` of `modelsShard4`: entries `3369` to `3400` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c29_g0 ++ … ++ modelsShard4_c29_g7`.
The theorem `certsShard4_c29_ok` in `Cert4/Part9.lean` checks it with `checkModelList`. -/
def modelsShard4_c29 : List ModelSpec :=
  modelsShard4_c29_g0 ++ modelsShard4_c29_g1 ++ modelsShard4_c29_g2 ++ modelsShard4_c29_g3 ++ modelsShard4_c29_g4 ++ modelsShard4_c29_g5 ++ modelsShard4_c29_g6 ++ modelsShard4_c29_g7

/-- Group `0` of `modelsShard4_c30`: entries `3401` to `3404` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g0 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 4, 6, 8, 9, 11], [0, 1, 10, 3, 13, 7, 4]⟩,
  ⟨7, 0, 1, [3, 4, 5, 6, 8, 9, 11], [0, 2, 5, 7, 1, 9, 4]⟩,
  ⟨7, 0, 1, [0, 3, 4, 7, 8, 9, 11], [0, 1, 10, 2, 13, 7, 4]⟩,
  ⟨7, 0, 1, [0, 3, 5, 7, 8, 9, 11], [0, 1, 8, 2, 13, 7, 4]⟩
]

/-- Group `1` of `modelsShard4_c30`: entries `3405` to `3408` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g1 : List ModelSpec := [
  ⟨7, 0, 1, [2, 3, 5, 7, 8, 9, 11], [0, 2, 4, 5, 13, 12, 11]⟩,
  ⟨7, 0, 1, [0, 4, 5, 7, 8, 9, 11], [0, 1, 10, 11, 3, 2, 5]⟩,
  ⟨7, 0, 1, [3, 4, 5, 7, 8, 9, 11], [0, 2, 5, 13, 1, 9, 4]⟩,
  ⟨7, 0, 1, [0, 4, 6, 7, 8, 9, 11], [0, 1, 7, 11, 3, 2, 5]⟩
]

/-- Group `2` of `modelsShard4_c30`: entries `3409` to `3412` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g2 : List ModelSpec := [
  ⟨7, 0, 1, [3, 4, 6, 7, 8, 9, 11], [0, 2, 7, 13, 1, 9, 4]⟩,
  ⟨7, 0, 1, [4, 5, 6, 7, 8, 9, 11], [0, 2, 5, 10, 11, 3, 14]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 7, 10, 11], [0, 1, 10, 8, 2, 11, 4]⟩,
  ⟨7, 0, 1, [0, 3, 4, 6, 7, 10, 11], [0, 1, 10, 3, 2, 11, 4]⟩
]

/-- Group `3` of `modelsShard4_c30`: entries `3413` to `3416` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g3 : List ModelSpec := [
  ⟨7, 0, 1, [1, 2, 3, 5, 8, 10, 11], [0, 2, 5, 11, 15, 9, 1]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 8, 10, 11], [0, 1, 10, 8, 13, 11, 4]⟩,
  ⟨7, 0, 1, [0, 3, 4, 6, 8, 10, 11], [0, 1, 10, 3, 13, 11, 4]⟩,
  ⟨7, 0, 1, [0, 3, 5, 6, 8, 10, 11], [0, 1, 8, 3, 13, 11, 4]⟩
]

/-- Group `4` of `modelsShard4_c30`: entries `3417` to `3420` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g4 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 5, 7, 8, 10, 11], [0, 1, 8, 2, 13, 11, 4]⟩,
  ⟨7, 0, 1, [1, 3, 5, 7, 8, 10, 11], [0, 4, 2, 3, 12, 5, 10]⟩,
  ⟨7, 0, 1, [2, 3, 5, 7, 8, 10, 11], [0, 2, 4, 5, 13, 3, 11]⟩,
  ⟨7, 0, 1, [0, 4, 6, 7, 8, 10, 11], [0, 1, 7, 11, 3, 13, 5]⟩
]

/-- Group `5` of `modelsShard4_c30`: entries `3421` to `3424` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g5 : List ModelSpec := [
  ⟨7, 0, 1, [3, 4, 6, 7, 8, 10, 11], [0, 2, 7, 13, 1, 8, 4]⟩,
  ⟨7, 0, 1, [0, 3, 5, 7, 9, 10, 11], [0, 1, 8, 2, 7, 11, 4]⟩,
  ⟨7, 0, 1, [1, 3, 5, 7, 9, 10, 11], [0, 4, 2, 3, 13, 5, 10]⟩,
  ⟨7, 0, 1, [3, 4, 6, 7, 9, 10, 11], [0, 2, 7, 13, 9, 8, 4]⟩
]

/-- Group `6` of `modelsShard4_c30`: entries `3425` to `3428` of `enumMode1Models` (`4` models). -/
def modelsShard4_c30_g6 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 5, 8, 9, 10, 11], [0, 1, 8, 13, 7, 11, 4]⟩,
  ⟨7, 0, 1, [1, 3, 5, 8, 9, 10, 11], [0, 4, 2, 12, 13, 5, 10]⟩,
  ⟨7, 0, 1, [2, 3, 5, 8, 9, 10, 11], [0, 2, 4, 13, 12, 3, 11]⟩,
  ⟨7, 0, 1, [3, 4, 6, 8, 9, 10, 11], [0, 2, 7, 1, 9, 8, 4]⟩
]

/-- Group `7` of `modelsShard4_c30`: entries `3429` to `3430` of `enumMode1Models` (`2` models). -/
def modelsShard4_c30_g7 : List ModelSpec := [
  ⟨7, 0, 1, [3, 5, 6, 8, 9, 10, 11], [0, 4, 3, 10, 5, 15, 14]⟩,
  ⟨7, 0, 1, [1, 3, 7, 8, 9, 10, 11], [0, 4, 3, 12, 13, 5, 10]⟩
]

/-- Chunk `30` of `modelsShard4`: entries `3401` to `3430` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard4_c30_g0 ++ … ++ modelsShard4_c30_g7`.
The theorem `certsShard4_c30_ok` in `Cert4/Part10.lean` checks it with `checkModelList`. -/
def modelsShard4_c30 : List ModelSpec :=
  modelsShard4_c30_g0 ++ modelsShard4_c30_g1 ++ modelsShard4_c30_g2 ++ modelsShard4_c30_g3 ++ modelsShard4_c30_g4 ++ modelsShard4_c30_g5 ++ modelsShard4_c30_g6 ++ modelsShard4_c30_g7

/-- Group `0` of `modelsShard4_c31`: entries `3431` to `3434` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g0 : List ModelSpec := [
  ⟨7, 0, 1, [3, 5, 7, 8, 9, 10, 11], [0, 4, 11, 1, 14, 15, 5]⟩,
  ⟨7, 0, 1, [4, 6, 7, 8, 9, 10, 11], [0, 4, 8, 2, 13, 12, 6]⟩,
  ⟨7, 0, 1, [0, 1, 2, 4, 6, 11, 12], [0, 1, 10, 15, 11, 9, 6]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 6, 11, 12], [0, 1, 10, 8, 3, 4, 14]⟩
]

/-- Group `1` of `modelsShard4_c31`: entries `3435` to `3438` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g1 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 4, 5, 7, 11, 12], [0, 1, 10, 8, 2, 4, 14]⟩,
  ⟨7, 0, 1, [0, 3, 4, 6, 7, 11, 12], [0, 1, 10, 3, 2, 4, 14]⟩,
  ⟨7, 0, 1, [0, 4, 5, 6, 7, 11, 12], [0, 1, 10, 7, 11, 5, 4]⟩,
  ⟨7, 0, 1, [0, 3, 4, 5, 8, 11, 12], [0, 1, 10, 8, 13, 4, 14]⟩
]

/-- Group `2` of `modelsShard4_c31`: entries `3439` to `3442` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g2 : List ModelSpec := [
  ⟨7, 0, 1, [0, 1, 4, 6, 8, 11, 12], [0, 1, 8, 13, 11, 14, 6]⟩,
  ⟨7, 0, 1, [0, 2, 4, 6, 8, 11, 12], [0, 1, 8, 13, 3, 6, 14]⟩,
  ⟨7, 0, 1, [0, 4, 5, 6, 8, 11, 12], [0, 1, 10, 7, 3, 5, 4]⟩,
  ⟨7, 0, 1, [0, 4, 5, 7, 8, 11, 12], [0, 1, 10, 11, 3, 5, 4]⟩
]

/-- Group `3` of `modelsShard4_c31`: entries `3443` to `3446` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g3 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 4, 7, 9, 11, 12], [0, 1, 10, 2, 7, 4, 14]⟩,
  ⟨7, 0, 1, [0, 4, 6, 7, 9, 11, 12], [0, 1, 7, 11, 2, 5, 4]⟩,
  ⟨7, 0, 1, [0, 1, 4, 8, 9, 11, 12], [0, 1, 8, 11, 3, 14, 6]⟩,
  ⟨7, 0, 1, [1, 2, 4, 8, 9, 11, 12], [0, 2, 4, 15, 3, 1, 13]⟩
]

/-- Group `4` of `modelsShard4_c31`: entries `3447` to `3450` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g4 : List ModelSpec := [
  ⟨7, 0, 1, [0, 3, 4, 8, 9, 11, 12], [0, 1, 10, 13, 7, 4, 14]⟩,
  ⟨7, 0, 1, [0, 4, 6, 8, 9, 11, 12], [0, 1, 7, 2, 3, 4, 5]⟩,
  ⟨7, 0, 1, [1, 4, 6, 8, 9, 11, 12], [0, 4, 1, 15, 7, 10, 2]⟩,
  ⟨7, 0, 1, [3, 4, 6, 8, 9, 11, 12], [0, 2, 7, 1, 9, 4, 12]⟩
]

/-- Group `5` of `modelsShard4_c31`: entries `3451` to `3454` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g5 : List ModelSpec := [
  ⟨7, 0, 1, [4, 6, 7, 8, 9, 11, 12], [0, 4, 8, 2, 13, 6, 9]⟩,
  ⟨7, 0, 1, [0, 4, 6, 7, 10, 11, 12], [0, 1, 7, 11, 13, 5, 4]⟩,
  ⟨8, 0, 1, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 10, 8, 15, 12, 11, 3]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9], [0, 1, 10, 8, 3, 2, 13, 7]⟩
]

/-- Group `6` of `modelsShard4_c31`: entries `3455` to `3458` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g6 : List ModelSpec := [
  ⟨8, 0, 1, [0, 1, 2, 3, 4, 5, 7, 10], [0, 1, 10, 8, 15, 12, 3, 7]⟩,
  ⟨8, 0, 1, [0, 1, 2, 3, 4, 6, 7, 10], [0, 1, 10, 8, 15, 11, 3, 7]⟩,
  ⟨8, 0, 1, [0, 1, 2, 3, 5, 6, 7, 10], [0, 1, 10, 8, 12, 11, 3, 7]⟩,
  ⟨8, 0, 1, [0, 1, 3, 4, 5, 6, 7, 10], [0, 1, 8, 15, 12, 11, 3, 7]⟩
]

/-- Group `7` of `modelsShard4_c31`: entries `3459` to `3462` of `enumMode1Models` (`4` models). -/
def modelsShard4_c31_g7 : List ModelSpec := [
  ⟨8, 0, 1, [1, 2, 3, 4, 5, 6, 7, 10], [0, 2, 5, 6, 11, 8, 7, 9]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 8, 10], [0, 1, 10, 8, 3, 2, 13, 11]⟩,
  ⟨8, 0, 1, [1, 2, 3, 5, 7, 8, 9, 10], [0, 2, 5, 11, 7, 15, 3, 9]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 8, 9, 10], [0, 1, 10, 8, 2, 13, 7, 11]⟩
]

/-- Chunk `31` of `modelsShard4`: entries `3431` to `3462` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c31_g0 ++ … ++ modelsShard4_c31_g7`.
The theorem `certsShard4_c31_ok` in `Cert4/Part10.lean` checks it with `checkModelList`. -/
def modelsShard4_c31 : List ModelSpec :=
  modelsShard4_c31_g0 ++ modelsShard4_c31_g1 ++ modelsShard4_c31_g2 ++ modelsShard4_c31_g3 ++ modelsShard4_c31_g4 ++ modelsShard4_c31_g5 ++ modelsShard4_c31_g6 ++ modelsShard4_c31_g7

/-- Group `0` of `modelsShard4_c32`: entries `3463` to `3466` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g0 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 6, 7, 8, 9, 10], [0, 1, 10, 3, 2, 13, 7, 11]⟩,
  ⟨8, 0, 1, [0, 3, 5, 6, 7, 8, 9, 10], [0, 1, 8, 3, 2, 13, 7, 11]⟩,
  ⟨8, 0, 1, [3, 4, 5, 6, 7, 8, 9, 10], [0, 2, 5, 7, 13, 1, 9, 8]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 8, 11], [0, 1, 10, 8, 3, 2, 13, 4]⟩
]

/-- Group `1` of `modelsShard4_c32`: entries `3467` to `3470` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g1 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 9, 11], [0, 1, 10, 8, 3, 2, 7, 4]⟩,
  ⟨8, 0, 1, [0, 1, 2, 4, 6, 8, 9, 11], [0, 1, 10, 15, 11, 13, 2, 9]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 8, 9, 11], [0, 1, 10, 8, 3, 13, 7, 4]⟩,
  ⟨8, 0, 1, [1, 2, 3, 5, 7, 8, 9, 11], [0, 2, 5, 11, 7, 15, 3, 1]⟩
]

/-- Group `2` of `modelsShard4_c32`: entries `3471` to `3474` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g2 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 8, 9, 11], [0, 1, 10, 8, 2, 13, 7, 4]⟩,
  ⟨8, 0, 1, [0, 3, 4, 6, 7, 8, 9, 11], [0, 1, 10, 3, 2, 13, 7, 4]⟩,
  ⟨8, 0, 1, [0, 4, 5, 6, 7, 8, 9, 11], [0, 1, 10, 7, 11, 3, 2, 5]⟩,
  ⟨8, 0, 1, [3, 4, 5, 6, 7, 8, 9, 11], [0, 2, 5, 7, 13, 1, 9, 4]⟩
]

/-- Group `3` of `modelsShard4_c32`: entries `3475` to `3478` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g3 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 10, 11], [0, 1, 10, 8, 3, 2, 11, 4]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 8, 10, 11], [0, 1, 10, 8, 3, 13, 11, 4]⟩,
  ⟨8, 0, 1, [1, 2, 3, 5, 7, 8, 10, 11], [0, 2, 5, 11, 7, 15, 9, 1]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 8, 10, 11], [0, 1, 10, 8, 2, 13, 11, 4]⟩
]

/-- Group `4` of `modelsShard4_c32`: entries `3479` to `3482` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g4 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 6, 7, 8, 10, 11], [0, 1, 10, 3, 2, 13, 11, 4]⟩,
  ⟨8, 0, 1, [0, 3, 5, 6, 7, 8, 10, 11], [0, 1, 8, 3, 2, 13, 11, 4]⟩,
  ⟨8, 0, 1, [0, 4, 5, 6, 7, 8, 10, 11], [0, 1, 10, 7, 11, 3, 13, 5]⟩,
  ⟨8, 0, 1, [3, 4, 5, 6, 7, 8, 10, 11], [0, 2, 5, 7, 13, 1, 8, 4]⟩
]

/-- Group `5` of `modelsShard4_c32`: entries `3483` to `3486` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g5 : List ModelSpec := [
  ⟨8, 0, 1, [1, 2, 3, 5, 7, 9, 10, 11], [0, 2, 5, 11, 7, 3, 9, 1]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 9, 10, 11], [0, 1, 10, 8, 2, 7, 11, 4]⟩,
  ⟨8, 0, 1, [0, 3, 4, 6, 7, 9, 10, 11], [0, 1, 10, 3, 2, 7, 11, 4]⟩,
  ⟨8, 0, 1, [0, 3, 5, 6, 7, 9, 10, 11], [0, 1, 8, 3, 2, 7, 11, 4]⟩
]

/-- Group `6` of `modelsShard4_c32`: entries `3487` to `3490` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g6 : List ModelSpec := [
  ⟨8, 0, 1, [3, 4, 5, 6, 7, 9, 10, 11], [0, 2, 5, 7, 13, 9, 8, 4]⟩,
  ⟨8, 0, 1, [1, 2, 3, 5, 8, 9, 10, 11], [0, 2, 5, 11, 15, 3, 9, 1]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 8, 9, 10, 11], [0, 1, 10, 8, 13, 7, 11, 4]⟩,
  ⟨8, 0, 1, [0, 3, 4, 6, 8, 9, 10, 11], [0, 1, 10, 3, 13, 7, 11, 4]⟩
]

/-- Group `7` of `modelsShard4_c32`: entries `3491` to `3494` of `enumMode1Models` (`4` models). -/
def modelsShard4_c32_g7 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 5, 6, 8, 9, 10, 11], [0, 1, 8, 3, 13, 7, 11, 4]⟩,
  ⟨8, 0, 1, [3, 4, 5, 6, 8, 9, 10, 11], [0, 2, 5, 7, 1, 9, 8, 4]⟩,
  ⟨8, 0, 1, [1, 2, 3, 7, 8, 9, 10, 11], [0, 2, 5, 7, 15, 3, 9, 1]⟩,
  ⟨8, 0, 1, [0, 3, 5, 7, 8, 9, 10, 11], [0, 1, 8, 2, 13, 7, 11, 4]⟩
]

/-- Chunk `32` of `modelsShard4`: entries `3463` to `3494` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c32_g0 ++ … ++ modelsShard4_c32_g7`.
The theorem `certsShard4_c32_ok` in `Cert4/Part11.lean` checks it with `checkModelList`. -/
def modelsShard4_c32 : List ModelSpec :=
  modelsShard4_c32_g0 ++ modelsShard4_c32_g1 ++ modelsShard4_c32_g2 ++ modelsShard4_c32_g3 ++ modelsShard4_c32_g4 ++ modelsShard4_c32_g5 ++ modelsShard4_c32_g6 ++ modelsShard4_c32_g7

/-- Group `0` of `modelsShard4_c33`: entries `3495` to `3498` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g0 : List ModelSpec := [
  ⟨8, 0, 1, [1, 3, 5, 7, 8, 9, 10, 11], [0, 4, 2, 3, 12, 13, 5, 10]⟩,
  ⟨8, 0, 1, [2, 3, 5, 7, 8, 9, 10, 11], [0, 2, 4, 5, 13, 12, 3, 11]⟩,
  ⟨8, 0, 1, [0, 4, 6, 7, 8, 9, 10, 11], [0, 1, 7, 11, 3, 2, 13, 5]⟩,
  ⟨8, 0, 1, [3, 4, 6, 7, 8, 9, 10, 11], [0, 2, 7, 13, 1, 9, 8, 4]⟩
]

/-- Group `1` of `modelsShard4_c33`: entries `3499` to `3502` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g1 : List ModelSpec := [
  ⟨8, 0, 1, [3, 5, 6, 7, 8, 9, 10, 11], [0, 4, 3, 11, 10, 5, 15, 14]⟩,
  ⟨8, 0, 1, [4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 5, 10, 11, 3, 15, 14]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 11, 12], [0, 1, 10, 8, 3, 2, 4, 14]⟩,
  ⟨8, 0, 1, [0, 1, 2, 4, 6, 8, 11, 12], [0, 1, 10, 15, 11, 13, 9, 6]⟩
]

/-- Group `2` of `modelsShard4_c33`: entries `3503` to `3506` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g2 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 8, 11, 12], [0, 1, 10, 8, 3, 13, 4, 14]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 8, 11, 12], [0, 1, 10, 8, 2, 13, 4, 14]⟩,
  ⟨8, 0, 1, [0, 4, 5, 6, 7, 8, 11, 12], [0, 1, 10, 7, 11, 3, 5, 4]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 9, 11, 12], [0, 1, 10, 8, 2, 7, 4, 14]⟩
]

/-- Group `3` of `modelsShard4_c33`: entries `3507` to `3510` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g3 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 6, 7, 9, 11, 12], [0, 1, 10, 3, 2, 7, 4, 14]⟩,
  ⟨8, 0, 1, [0, 4, 5, 6, 7, 9, 11, 12], [0, 1, 10, 7, 11, 2, 5, 4]⟩,
  ⟨8, 0, 1, [0, 1, 2, 4, 8, 9, 11, 12], [0, 1, 10, 15, 13, 2, 9, 6]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 8, 9, 11, 12], [0, 1, 10, 8, 13, 7, 4, 14]⟩
]

/-- Group `4` of `modelsShard4_c33`: entries `3511` to `3514` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g4 : List ModelSpec := [
  ⟨8, 0, 1, [0, 1, 4, 6, 8, 9, 11, 12], [0, 1, 8, 13, 11, 3, 14, 6]⟩,
  ⟨8, 0, 1, [1, 2, 4, 6, 8, 9, 11, 12], [0, 2, 4, 10, 15, 3, 1, 13]⟩,
  ⟨8, 0, 1, [0, 3, 4, 6, 8, 9, 11, 12], [0, 1, 10, 3, 13, 7, 4, 14]⟩,
  ⟨8, 0, 1, [3, 4, 5, 6, 8, 9, 11, 12], [0, 2, 5, 7, 1, 9, 4, 12]⟩
]

/-- Group `5` of `modelsShard4_c33`: entries `3515` to `3518` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g5 : List ModelSpec := [
  ⟨8, 0, 1, [0, 3, 4, 7, 8, 9, 11, 12], [0, 1, 10, 2, 13, 7, 4, 14]⟩,
  ⟨8, 0, 1, [0, 4, 5, 7, 8, 9, 11, 12], [0, 1, 10, 11, 3, 2, 5, 4]⟩,
  ⟨8, 0, 1, [0, 4, 6, 7, 8, 9, 11, 12], [0, 1, 7, 11, 3, 2, 5, 4]⟩,
  ⟨8, 0, 1, [3, 4, 6, 7, 8, 9, 11, 12], [0, 2, 7, 13, 1, 9, 4, 12]⟩
]

/-- Group `6` of `modelsShard4_c33`: entries `3519` to `3522` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g6 : List ModelSpec := [
  ⟨8, 0, 1, [4, 5, 6, 7, 8, 9, 11, 12], [0, 2, 5, 10, 11, 3, 14, 6]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 7, 10, 11, 12], [0, 1, 10, 8, 2, 11, 4, 14]⟩,
  ⟨8, 0, 1, [0, 3, 4, 6, 7, 10, 11, 12], [0, 1, 10, 3, 2, 11, 4, 14]⟩,
  ⟨8, 0, 1, [0, 4, 6, 7, 8, 10, 11, 12], [0, 1, 7, 11, 3, 13, 5, 4]⟩
]

/-- Group `7` of `modelsShard4_c33`: entries `3523` to `3526` of `enumMode1Models` (`4` models). -/
def modelsShard4_c33_g7 : List ModelSpec := [
  ⟨8, 0, 1, [3, 5, 7, 8, 9, 10, 11, 12], [0, 4, 11, 1, 14, 15, 5, 10]⟩,
  ⟨8, 0, 1, [4, 6, 7, 8, 9, 10, 11, 12], [0, 4, 8, 2, 13, 12, 6, 9]⟩,
  ⟨8, 0, 1, [0, 1, 3, 4, 5, 7, 10, 13], [0, 1, 8, 15, 12, 3, 7, 14]⟩,
  ⟨8, 0, 1, [0, 2, 3, 4, 5, 7, 10, 13], [0, 1, 10, 8, 15, 7, 2, 4]⟩
]

/-- Chunk `33` of `modelsShard4`: entries `3495` to `3526` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c33_g0 ++ … ++ modelsShard4_c33_g7`.
The theorem `certsShard4_c33_ok` in `Cert4/Part11.lean` checks it with `checkModelList`. -/
def modelsShard4_c33 : List ModelSpec :=
  modelsShard4_c33_g0 ++ modelsShard4_c33_g1 ++ modelsShard4_c33_g2 ++ modelsShard4_c33_g3 ++ modelsShard4_c33_g4 ++ modelsShard4_c33_g5 ++ modelsShard4_c33_g6 ++ modelsShard4_c33_g7

/-- Group `0` of `modelsShard4_c34`: entries `3527` to `3530` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g0 : List ModelSpec := [
  ⟨8, 0, 1, [1, 2, 3, 4, 5, 7, 10, 13], [0, 2, 5, 6, 11, 7, 9, 12]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 10, 13], [0, 1, 10, 8, 3, 2, 11, 5]⟩,
  ⟨8, 0, 1, [1, 3, 4, 5, 6, 7, 10, 13], [0, 4, 6, 13, 15, 7, 14, 10]⟩,
  ⟨8, 0, 1, [2, 3, 4, 5, 6, 7, 10, 13], [0, 2, 5, 6, 1, 9, 13, 4]⟩
]

/-- Group `1` of `modelsShard4_c34`: entries `3531` to `3534` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g1 : List ModelSpec := [
  ⟨8, 0, 1, [1, 2, 3, 4, 5, 7, 10, 14], [0, 2, 5, 6, 11, 7, 9, 4]⟩,
  ⟨8, 0, 1, [0, 3, 4, 5, 6, 7, 10, 14], [0, 1, 10, 8, 3, 2, 11, 9]⟩,
  ⟨8, 0, 1, [0, 4, 6, 8, 9, 11, 12, 14], [0, 1, 7, 2, 3, 4, 5, 6]⟩,
  ⟨9, 0, 1, [0, 1, 2, 3, 4, 5, 6, 7, 10], [0, 1, 10, 8, 15, 12, 11, 3, 7]⟩
]

/-- Group `2` of `modelsShard4_c34`: entries `3535` to `3538` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g2 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 10, 8, 3, 2, 13, 7, 11]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 11], [0, 1, 10, 8, 3, 2, 13, 7, 4]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 8, 10, 11], [0, 1, 10, 8, 3, 2, 13, 11, 4]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 9, 10, 11], [0, 1, 10, 8, 3, 2, 7, 11, 4]⟩
]

/-- Group `3` of `modelsShard4_c34`: entries `3539` to `3542` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g3 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 10, 8, 3, 13, 7, 11, 4]⟩,
  ⟨9, 0, 1, [1, 2, 3, 5, 7, 8, 9, 10, 11], [0, 2, 5, 11, 7, 15, 3, 9, 1]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 7, 8, 9, 10, 11], [0, 1, 10, 8, 2, 13, 7, 11, 4]⟩,
  ⟨9, 0, 1, [0, 3, 4, 6, 7, 8, 9, 10, 11], [0, 1, 10, 3, 2, 13, 7, 11, 4]⟩
]

/-- Group `4` of `modelsShard4_c34`: entries `3543` to `3546` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g4 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 5, 6, 7, 8, 9, 10, 11], [0, 1, 8, 3, 2, 13, 7, 11, 4]⟩,
  ⟨9, 0, 1, [0, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 10, 7, 11, 3, 2, 13, 5]⟩,
  ⟨9, 0, 1, [3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 2, 5, 7, 13, 1, 9, 8, 4]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 8, 11, 12], [0, 1, 10, 8, 3, 2, 13, 4, 14]⟩
]

/-- Group `5` of `modelsShard4_c34`: entries `3547` to `3550` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g5 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 9, 11, 12], [0, 1, 10, 8, 3, 2, 7, 4, 14]⟩,
  ⟨9, 0, 1, [0, 1, 2, 4, 6, 8, 9, 11, 12], [0, 1, 10, 15, 11, 13, 2, 9, 6]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 8, 9, 11, 12], [0, 1, 10, 8, 3, 13, 7, 4, 14]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 7, 8, 9, 11, 12], [0, 1, 10, 8, 2, 13, 7, 4, 14]⟩
]

/-- Group `6` of `modelsShard4_c34`: entries `3551` to `3554` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g6 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 4, 6, 7, 8, 9, 11, 12], [0, 1, 10, 3, 2, 13, 7, 4, 14]⟩,
  ⟨9, 0, 1, [0, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 10, 7, 11, 3, 2, 5, 4]⟩,
  ⟨9, 0, 1, [3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 2, 5, 7, 13, 1, 9, 4, 12]⟩,
  ⟨9, 0, 1, [0, 3, 4, 5, 6, 7, 10, 11, 12], [0, 1, 10, 8, 3, 2, 11, 4, 14]⟩
]

/-- Group `7` of `modelsShard4_c34`: entries `3555` to `3558` of `enumMode1Models` (`4` models). -/
def modelsShard4_c34_g7 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 4, 5, 7, 8, 10, 11, 12], [0, 1, 10, 8, 2, 13, 11, 4, 14]⟩,
  ⟨9, 0, 1, [0, 3, 4, 6, 7, 8, 10, 11, 12], [0, 1, 10, 3, 2, 13, 11, 4, 14]⟩,
  ⟨9, 0, 1, [0, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 10, 7, 11, 3, 13, 5, 4]⟩,
  ⟨9, 0, 1, [0, 3, 5, 7, 8, 9, 10, 11, 12], [0, 1, 8, 2, 13, 7, 11, 4, 14]⟩
]

/-- Chunk `34` of `modelsShard4`: entries `3527` to `3558` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c34_g0 ++ … ++ modelsShard4_c34_g7`.
The theorem `certsShard4_c34_ok` in `Cert4/Part12.lean` checks it with `checkModelList`. -/
def modelsShard4_c34 : List ModelSpec :=
  modelsShard4_c34_g0 ++ modelsShard4_c34_g1 ++ modelsShard4_c34_g2 ++ modelsShard4_c34_g3 ++ modelsShard4_c34_g4 ++ modelsShard4_c34_g5 ++ modelsShard4_c34_g6 ++ modelsShard4_c34_g7

/-- Group `0` of `modelsShard4_c35`: entries `3559` to `3562` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g0 : List ModelSpec := [
  ⟨9, 0, 1, [0, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 7, 11, 3, 2, 13, 5, 4]⟩,
  ⟨9, 0, 1, [3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 2, 7, 13, 1, 9, 8, 4, 12]⟩,
  ⟨9, 0, 1, [0, 1, 2, 3, 4, 5, 7, 10, 13], [0, 1, 10, 8, 15, 12, 3, 7, 14]⟩,
  ⟨9, 0, 1, [0, 1, 3, 4, 5, 6, 7, 10, 13], [0, 1, 8, 15, 12, 11, 3, 7, 14]⟩
]

/-- Group `1` of `modelsShard4_c35`: entries `3563` to `3566` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g1 : List ModelSpec := [
  ⟨9, 0, 1, [0, 2, 3, 4, 5, 6, 7, 10, 13], [0, 1, 10, 8, 15, 13, 7, 2, 4]⟩,
  ⟨9, 0, 1, [1, 2, 3, 4, 5, 6, 7, 10, 13], [0, 2, 5, 6, 11, 8, 7, 9, 12]⟩,
  ⟨9, 0, 1, [0, 1, 2, 3, 4, 5, 7, 10, 14], [0, 1, 10, 8, 15, 12, 3, 7, 4]⟩,
  ⟨9, 0, 1, [0, 1, 3, 4, 5, 6, 7, 10, 14], [0, 1, 8, 15, 12, 11, 3, 7, 4]⟩
]

/-- Group `2` of `modelsShard4_c35`: entries `3567` to `3570` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g2 : List ModelSpec := [
  ⟨9, 0, 1, [0, 3, 4, 6, 7, 8, 9, 11, 14], [0, 1, 10, 3, 2, 13, 7, 4, 9]⟩,
  ⟨9, 0, 1, [0, 1, 4, 6, 8, 9, 11, 12, 14], [0, 1, 8, 13, 11, 3, 14, 6, 5]⟩,
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 10, 8, 3, 2, 13, 7, 11, 4]⟩,
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 10, 8, 3, 2, 13, 7, 4, 14]⟩
]

/-- Group `3` of `modelsShard4_c35`: entries `3571` to `3574` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g3 : List ModelSpec := [
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 10, 8, 3, 2, 13, 11, 4, 14]⟩,
  ⟨10, 0, 1, [1, 2, 3, 5, 7, 8, 9, 10, 11, 12], [0, 2, 5, 11, 7, 15, 3, 9, 1, 13]⟩,
  ⟨10, 0, 1, [0, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 1, 10, 8, 2, 13, 7, 11, 4, 14]⟩,
  ⟨10, 0, 1, [0, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 10, 3, 2, 13, 7, 11, 4, 14]⟩
]

/-- Group `4` of `modelsShard4_c35`: entries `3575` to `3578` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g4 : List ModelSpec := [
  ⟨10, 0, 1, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 2, 5, 7, 13, 1, 9, 8, 4, 12]⟩,
  ⟨10, 0, 1, [0, 1, 2, 3, 4, 5, 6, 7, 10, 13], [0, 1, 10, 8, 15, 12, 11, 3, 7, 14]⟩,
  ⟨10, 0, 1, [0, 1, 2, 3, 4, 5, 6, 7, 10, 14], [0, 1, 10, 8, 15, 12, 11, 3, 7, 4]⟩,
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 10, 14], [0, 1, 10, 8, 3, 2, 13, 7, 11, 9]⟩
]

/-- Group `5` of `modelsShard4_c35`: entries `3579` to `3582` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g5 : List ModelSpec := [
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 11, 14], [0, 1, 10, 8, 3, 2, 13, 7, 4, 9]⟩,
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 7, 8, 10, 11, 14], [0, 1, 10, 8, 3, 2, 13, 11, 4, 9]⟩,
  ⟨10, 0, 1, [0, 1, 2, 4, 6, 8, 9, 11, 12, 14], [0, 1, 10, 15, 11, 13, 2, 9, 6, 4]⟩,
  ⟨10, 0, 1, [0, 3, 4, 5, 6, 8, 9, 11, 12, 14], [0, 1, 10, 8, 3, 13, 7, 4, 14, 9]⟩
]

/-- Group `6` of `modelsShard4_c35`: entries `3583` to `3586` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g6 : List ModelSpec := [
  ⟨10, 0, 1, [0, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 10, 7, 11, 3, 2, 5, 4, 6]⟩,
  ⟨11, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 10, 8, 3, 2, 13, 7, 11, 4, 14]⟩,
  ⟨11, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14], [0, 1, 10, 8, 3, 2, 13, 7, 11, 4, 9]⟩,
  ⟨11, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 10, 8, 3, 2, 13, 7, 4, 14, 9]⟩
]

/-- Group `7` of `modelsShard4_c35`: entries `3587` to `3590` of `enumMode1Models` (`4` models). -/
def modelsShard4_c35_g7 : List ModelSpec := [
  ⟨12, 0, 1, [0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [0, 1, 10, 8, 3, 2, 13, 7, 11, 4, 14, 9]⟩,
  ⟨4, 1, 1, [0, 1, 2, 3], [0, 1, 2, 3]⟩,
  ⟨4, 1, 1, [0, 1, 2, 4], [0, 1, 2, 4]⟩,
  ⟨4, 1, 1, [0, 1, 3, 4], [0, 1, 2, 5]⟩
]

/-- Chunk `35` of `modelsShard4`: entries `3559` to `3590` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard4_c35_g0 ++ … ++ modelsShard4_c35_g7`.
The theorem `certsShard4_c35_ok` in `Cert4/Part12.lean` checks it with `checkModelList`. -/
def modelsShard4_c35 : List ModelSpec :=
  modelsShard4_c35_g0 ++ modelsShard4_c35_g1 ++ modelsShard4_c35_g2 ++ modelsShard4_c35_g3 ++ modelsShard4_c35_g4 ++ modelsShard4_c35_g5 ++ modelsShard4_c35_g6 ++ modelsShard4_c35_g7

/-- Group `0` of `modelsShard4_c36`: entries `3591` to `3594` of `enumMode1Models` (`4` models). -/
def modelsShard4_c36_g0 : List ModelSpec := [
  ⟨4, 1, 1, [0, 2, 3, 4], [0, 2, 3, 4]⟩,
  ⟨4, 1, 1, [0, 1, 4, 5], [0, 1, 4, 5]⟩,
  ⟨4, 1, 1, [0, 2, 4, 5], [0, 2, 4, 5]⟩,
  ⟨4, 1, 1, [2, 3, 4, 5], [0, 1, 6, 7]⟩
]

/-- Group `1` of `modelsShard4_c36`: entries `3595` to `3598` of `enumMode1Models` (`4` models). -/
def modelsShard4_c36_g1 : List ModelSpec := [
  ⟨4, 1, 1, [0, 2, 4, 6], [0, 2, 4, 6]⟩,
  ⟨4, 1, 1, [1, 2, 4, 6], [0, 2, 4, 7]⟩,
  ⟨4, 1, 1, [1, 3, 4, 6], [0, 2, 5, 7]⟩,
  ⟨4, 1, 1, [0, 1, 2, 8], [0, 1, 2, 8]⟩
]

/-- Group `2` of `modelsShard4_c36`: entries `3599` to `3602` of `enumMode1Models` (`4` models). -/
def modelsShard4_c36_g2 : List ModelSpec := [
  ⟨4, 1, 1, [0, 1, 3, 8], [0, 1, 2, 15]⟩,
  ⟨4, 1, 1, [0, 2, 3, 8], [0, 2, 3, 8]⟩,
  ⟨4, 1, 1, [1, 2, 3, 8], [0, 2, 3, 14]⟩,
  ⟨4, 1, 1, [0, 1, 4, 8], [0, 1, 4, 8]⟩
]

/-- Group `3` of `modelsShard4_c36`: entries `3603` to `3605` of `enumMode1Models` (`3` models). -/
def modelsShard4_c36_g3 : List ModelSpec := [
  ⟨4, 1, 1, [0, 2, 4, 8], [0, 2, 4, 8]⟩,
  ⟨4, 1, 1, [1, 2, 4, 8], [0, 2, 4, 14]⟩,
  ⟨4, 1, 1, [0, 4, 5, 8], [0, 4, 5, 8]⟩
]

/-- Chunk `36` of `modelsShard4`: entries `3591` to `3605` of `enumMode1Models` (`15` models), in the `4` groups `modelsShard4_c36_g0 ++ … ++ modelsShard4_c36_g3`.
The theorem `certsShard4_c36_ok` in `Cert4/Part12.lean` checks it with `checkModelList`. -/
def modelsShard4_c36 : List ModelSpec :=
  modelsShard4_c36_g0 ++ modelsShard4_c36_g1 ++ modelsShard4_c36_g2 ++ modelsShard4_c36_g3

/-- Group `0` of `modelsShard4_c37`: entries `3606` to `3609` of `enumMode1Models` (`4` models). -/
def modelsShard4_c37_g0 : List ModelSpec := [
  ⟨4, 1, 1, [1, 4, 5, 8], [0, 4, 5, 14]⟩,
  ⟨4, 1, 1, [0, 2, 7, 8], [0, 2, 7, 8]⟩,
  ⟨4, 1, 1, [0, 1, 8, 9], [0, 1, 8, 9]⟩,
  ⟨4, 1, 1, [2, 3, 8, 9], [0, 1, 10, 11]⟩
]

/-- Group `1` of `modelsShard4_c37`: entries `3610` to `3613` of `enumMode1Models` (`4` models). -/
def modelsShard4_c37_g1 : List ModelSpec := [
  ⟨5, 1, 1, [0, 1, 2, 3, 4], [0, 1, 2, 3, 4]⟩,
  ⟨5, 1, 1, [0, 1, 2, 4, 5], [0, 1, 2, 4, 5]⟩,
  ⟨5, 1, 1, [0, 2, 3, 4, 5], [0, 2, 3, 4, 5]⟩,
  ⟨5, 1, 1, [0, 1, 2, 4, 6], [0, 1, 2, 4, 6]⟩
]

/-- Group `2` of `modelsShard4_c37`: entries `3614` to `3617` of `enumMode1Models` (`4` models). -/
def modelsShard4_c37_g2 : List ModelSpec := [
  ⟨5, 1, 1, [0, 1, 3, 4, 6], [0, 1, 2, 5, 6]⟩,
  ⟨5, 1, 1, [0, 1, 2, 3, 8], [0, 1, 2, 3, 8]⟩,
  ⟨5, 1, 1, [0, 1, 2, 4, 8], [0, 1, 2, 4, 8]⟩,
  ⟨5, 1, 1, [0, 1, 3, 4, 8], [0, 1, 2, 5, 15]⟩
]

/-- Group `3` of `modelsShard4_c37`: entries `3618` to `3621` of `enumMode1Models` (`4` models). -/
def modelsShard4_c37_g3 : List ModelSpec := [
  ⟨5, 1, 1, [0, 2, 3, 4, 8], [0, 2, 3, 4, 8]⟩,
  ⟨5, 1, 1, [1, 2, 3, 4, 8], [0, 2, 3, 4, 14]⟩,
  ⟨5, 1, 1, [0, 1, 3, 5, 8], [0, 1, 2, 4, 15]⟩,
  ⟨5, 1, 1, [0, 2, 3, 5, 8], [0, 2, 3, 5, 8]⟩
]

/-- Group `4` of `modelsShard4_c37`: entries `3622` to `3625` of `enumMode1Models` (`4` models). -/
def modelsShard4_c37_g4 : List ModelSpec := [
  ⟨5, 1, 1, [1, 2, 3, 5, 8], [0, 2, 3, 5, 14]⟩,
  ⟨5, 1, 1, [0, 1, 4, 5, 8], [0, 1, 4, 5, 8]⟩,
  ⟨5, 1, 1, [0, 2, 4, 5, 8], [0, 2, 4, 5, 8]⟩,
  ⟨5, 1, 1, [1, 2, 4, 5, 8], [0, 2, 4, 5, 14]⟩
]

/-- Group `5` of `modelsShard4_c37`: entries `3626` to `3629` of `enumMode1Models` (`4` models). -/
def modelsShard4_c37_g5 : List ModelSpec := [
  ⟨5, 1, 1, [0, 3, 4, 5, 8], [0, 2, 5, 4, 15]⟩,
  ⟨5, 1, 1, [1, 3, 4, 5, 8], [0, 2, 5, 4, 9]⟩,
  ⟨5, 1, 1, [2, 3, 4, 5, 8], [0, 1, 6, 7, 10]⟩,
  ⟨5, 1, 1, [0, 2, 3, 6, 8], [0, 2, 3, 6, 8]⟩
]

/-- Group `6` of `modelsShard4_c37`: entries `3630` to `3632` of `enumMode1Models` (`3` models). -/
def modelsShard4_c37_g6 : List ModelSpec := [
  ⟨5, 1, 1, [0, 1, 4, 6, 8], [0, 1, 4, 6, 8]⟩,
  ⟨5, 1, 1, [0, 2, 4, 6, 8], [0, 2, 4, 6, 8]⟩,
  ⟨5, 1, 1, [1, 2, 4, 6, 8], [0, 2, 4, 7, 14]⟩
]

/-- Chunk `37` of `modelsShard4`: entries `3606` to `3632` of `enumMode1Models` (`27` models), in the `7` groups `modelsShard4_c37_g0 ++ … ++ modelsShard4_c37_g6`.
The theorem `certsShard4_c37_ok` in `Cert4/Part13.lean` checks it with `checkModelList`. -/
def modelsShard4_c37 : List ModelSpec :=
  modelsShard4_c37_g0 ++ modelsShard4_c37_g1 ++ modelsShard4_c37_g2 ++ modelsShard4_c37_g3 ++ modelsShard4_c37_g4 ++ modelsShard4_c37_g5 ++ modelsShard4_c37_g6

/-- Chunk `38` of `modelsShard4`: entry `3633` of `enumMode1Models` (`1` model).
The theorem `certsShard4_c38_ok` in `Cert4/Part14.lean` checks it with `checkModelList`. -/
def modelsShard4_c38 : List ModelSpec := [
  ⟨5, 1, 1, [1, 3, 5, 6, 8], [0, 2, 4, 7, 9]⟩
]

/-- Shard `4` of the model list: entries `2793` to `3633` of `enumMode1Models` (`841` models),
in the `39` chunks `modelsShard4_c0 ++ … ++ modelsShard4_c38`; `certsShard4_valid` in
`Cert4.lean` proves `∃ ts, checkModelList modelsShard4 ts = true`. -/
def modelsShard4 : List ModelSpec :=
  modelsShard4_c0 ++ modelsShard4_c1 ++ modelsShard4_c2 ++ modelsShard4_c3 ++ modelsShard4_c4 ++ modelsShard4_c5 ++ modelsShard4_c6 ++ modelsShard4_c7 ++ modelsShard4_c8 ++ modelsShard4_c9 ++ modelsShard4_c10 ++ modelsShard4_c11 ++ modelsShard4_c12 ++ modelsShard4_c13 ++ modelsShard4_c14 ++ modelsShard4_c15 ++ modelsShard4_c16 ++ modelsShard4_c17 ++ modelsShard4_c18 ++ modelsShard4_c19 ++ modelsShard4_c20 ++ modelsShard4_c21 ++ modelsShard4_c22 ++ modelsShard4_c23 ++ modelsShard4_c24 ++ modelsShard4_c25 ++ modelsShard4_c26 ++ modelsShard4_c27 ++ modelsShard4_c28 ++ modelsShard4_c29 ++ modelsShard4_c30 ++ modelsShard4_c31 ++ modelsShard4_c32 ++ modelsShard4_c33 ++ modelsShard4_c34 ++ modelsShard4_c35 ++ modelsShard4_c36 ++ modelsShard4_c37 ++ modelsShard4_c38

/-- Group `0` of `modelsShard5_c0`: entries `3634` to `3637` of `enumMode1Models` (`4` models). -/
def modelsShard5_c0_g0 : List ModelSpec := [
  ⟨5, 1, 1, [0, 4, 5, 6, 8], [0, 4, 5, 6, 8]⟩,
  ⟨5, 1, 1, [0, 1, 2, 7, 8], [0, 1, 2, 7, 8]⟩,
  ⟨5, 1, 1, [0, 2, 3, 7, 8], [0, 2, 3, 7, 8]⟩,
  ⟨5, 1, 1, [0, 1, 4, 7, 8], [0, 1, 4, 7, 8]⟩
]

/-- Group `1` of `modelsShard5_c0`: entries `3638` to `3641` of `enumMode1Models` (`4` models). -/
def modelsShard5_c0_g1 : List ModelSpec := [
  ⟨5, 1, 1, [0, 2, 4, 7, 8], [0, 2, 4, 7, 8]⟩,
  ⟨5, 1, 1, [0, 3, 4, 7, 8], [0, 2, 5, 7, 15]⟩,
  ⟨5, 1, 1, [0, 1, 6, 7, 8], [0, 1, 6, 7, 8]⟩,
  ⟨5, 1, 1, [0, 1, 2, 8, 9], [0, 1, 2, 8, 9]⟩
]

/-- Group `2` of `modelsShard5_c0`: entries `3642` to `3645` of `enumMode1Models` (`4` models). -/
def modelsShard5_c0_g2 : List ModelSpec := [
  ⟨5, 1, 1, [0, 2, 3, 8, 9], [0, 2, 3, 8, 9]⟩,
  ⟨5, 1, 1, [0, 1, 4, 8, 9], [0, 1, 4, 8, 9]⟩,
  ⟨5, 1, 1, [0, 4, 5, 8, 9], [0, 4, 5, 8, 9]⟩,
  ⟨5, 1, 1, [0, 4, 5, 8, 10], [0, 4, 5, 8, 10]⟩
]

/-- Group `3` of `modelsShard5_c0`: entry `3646` of `enumMode1Models` (`1` model). -/
def modelsShard5_c0_g3 : List ModelSpec := [
  ⟨5, 1, 1, [2, 4, 5, 8, 10], [0, 4, 11, 8, 10]⟩
]

/-- Chunk `0` of `modelsShard5`: entries `3634` to `3646` of `enumMode1Models` (`13` models), in the `4` groups `modelsShard5_c0_g0 ++ … ++ modelsShard5_c0_g3`.
The theorem `certsShard5_c0_ok` in `Cert5/Part0.lean` checks it with `checkModelList`. -/
def modelsShard5_c0 : List ModelSpec :=
  modelsShard5_c0_g0 ++ modelsShard5_c0_g1 ++ modelsShard5_c0_g2 ++ modelsShard5_c0_g3

/-- Chunk `1` of `modelsShard5`: entry `3647` of `enumMode1Models` (`1` model).
The theorem `certsShard5_c1_ok` in `Cert5/Part1.lean` checks it with `checkModelList`. -/
def modelsShard5_c1 : List ModelSpec := [
  ⟨5, 1, 1, [2, 5, 8, 9, 10], [0, 2, 1, 13, 10]⟩
]

/-- Chunk `2` of `modelsShard5`: entry `3648` of `enumMode1Models` (`1` model).
The theorem `certsShard5_c2_ok` in `Cert5/Part2.lean` checks it with `checkModelList`. -/
def modelsShard5_c2 : List ModelSpec := [
  ⟨5, 1, 1, [0, 6, 8, 9, 12], [0, 4, 1, 14, 8]⟩
]

/-- Group `0` of `modelsShard5_c3`: entries `3649` to `3652` of `enumMode1Models` (`4` models). -/
def modelsShard5_c3_g0 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 4, 6], [0, 1, 2, 3, 4, 6]⟩,
  ⟨6, 1, 1, [0, 1, 2, 4, 5, 6], [0, 1, 2, 4, 5, 6]⟩,
  ⟨6, 1, 1, [0, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6]⟩
]

/-- Group `1` of `modelsShard5_c3`: entries `3653` to `3656` of `enumMode1Models` (`4` models). -/
def modelsShard5_c3_g1 : List ModelSpec := [
  ⟨6, 1, 1, [1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 7]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 4, 8], [0, 1, 2, 3, 4, 8]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 5, 8], [0, 1, 2, 3, 5, 8]⟩,
  ⟨6, 1, 1, [0, 1, 2, 4, 5, 8], [0, 1, 2, 4, 5, 8]⟩
]

/-- Group `2` of `modelsShard5_c3`: entries `3657` to `3660` of `enumMode1Models` (`4` models). -/
def modelsShard5_c3_g2 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 3, 4, 5, 8], [0, 1, 2, 5, 4, 15]⟩,
  ⟨6, 1, 1, [0, 2, 3, 4, 5, 8], [0, 2, 3, 4, 5, 8]⟩,
  ⟨6, 1, 1, [1, 2, 3, 4, 5, 8], [0, 2, 3, 4, 5, 14]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 6, 8], [0, 1, 2, 3, 6, 8]⟩
]

/-- Group `3` of `modelsShard5_c3`: entries `3661` to `3664` of `enumMode1Models` (`4` models). -/
def modelsShard5_c3_g3 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 2, 4, 6, 8], [0, 1, 2, 4, 6, 8]⟩,
  ⟨6, 1, 1, [0, 1, 3, 4, 6, 8], [0, 1, 2, 5, 6, 15]⟩,
  ⟨6, 1, 1, [0, 2, 3, 4, 6, 8], [0, 2, 3, 4, 6, 8]⟩,
  ⟨6, 1, 1, [1, 2, 3, 4, 6, 8], [0, 2, 3, 4, 7, 14]⟩
]

/-- Group `4` of `modelsShard5_c3`: entries `3665` to `3668` of `enumMode1Models` (`4` models). -/
def modelsShard5_c3_g4 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 3, 5, 6, 8], [0, 1, 2, 4, 6, 15]⟩,
  ⟨6, 1, 1, [0, 2, 3, 5, 6, 8], [0, 2, 3, 5, 6, 8]⟩,
  ⟨6, 1, 1, [1, 2, 3, 5, 6, 8], [0, 2, 3, 5, 7, 14]⟩,
  ⟨6, 1, 1, [0, 1, 4, 5, 6, 8], [0, 1, 4, 5, 6, 8]⟩
]

/-- Group `5` of `modelsShard5_c3`: entries `3669` to `3672` of `enumMode1Models` (`4` models). -/
def modelsShard5_c3_g5 : List ModelSpec := [
  ⟨6, 1, 1, [0, 2, 4, 5, 6, 8], [0, 2, 4, 5, 6, 8]⟩,
  ⟨6, 1, 1, [0, 3, 4, 5, 6, 8], [0, 2, 5, 4, 6, 15]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 7, 8], [0, 1, 2, 3, 7, 8]⟩,
  ⟨6, 1, 1, [0, 1, 2, 4, 7, 8], [0, 1, 2, 4, 7, 8]⟩
]

/-- Chunk `3` of `modelsShard5`: entries `3649` to `3672` of `enumMode1Models` (`24` models), in the `6` groups `modelsShard5_c3_g0 ++ … ++ modelsShard5_c3_g5`.
The theorem `certsShard5_c3_ok` in `Cert5/Part3.lean` checks it with `checkModelList`. -/
def modelsShard5_c3 : List ModelSpec :=
  modelsShard5_c3_g0 ++ modelsShard5_c3_g1 ++ modelsShard5_c3_g2 ++ modelsShard5_c3_g3 ++ modelsShard5_c3_g4 ++ modelsShard5_c3_g5

/-- Group `0` of `modelsShard5_c4`: entries `3673` to `3676` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g0 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 3, 4, 7, 8], [0, 1, 2, 5, 7, 15]⟩,
  ⟨6, 1, 1, [0, 2, 3, 4, 7, 8], [0, 2, 3, 4, 7, 8]⟩,
  ⟨6, 1, 1, [0, 1, 2, 5, 7, 8], [0, 1, 2, 5, 7, 8]⟩,
  ⟨6, 1, 1, [0, 2, 3, 5, 7, 8], [0, 2, 3, 5, 7, 8]⟩
]

/-- Group `1` of `modelsShard5_c4`: entries `3677` to `3680` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g1 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 4, 5, 7, 8], [0, 1, 4, 5, 7, 8]⟩,
  ⟨6, 1, 1, [0, 1, 2, 6, 7, 8], [0, 1, 2, 6, 7, 8]⟩,
  ⟨6, 1, 1, [0, 1, 3, 6, 7, 8], [0, 1, 2, 6, 7, 15]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 8, 9], [0, 1, 2, 3, 8, 9]⟩
]

/-- Group `2` of `modelsShard5_c4`: entries `3681` to `3684` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g2 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 2, 4, 8, 9], [0, 1, 2, 4, 8, 9]⟩,
  ⟨6, 1, 1, [0, 1, 3, 4, 8, 9], [0, 1, 2, 5, 15, 14]⟩,
  ⟨6, 1, 1, [0, 2, 3, 4, 8, 9], [0, 2, 3, 4, 8, 9]⟩,
  ⟨6, 1, 1, [1, 2, 3, 4, 8, 9], [0, 2, 3, 4, 14, 15]⟩
]

/-- Group `3` of `modelsShard5_c4`: entries `3685` to `3688` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g3 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 4, 5, 8, 9], [0, 1, 4, 5, 8, 9]⟩,
  ⟨6, 1, 1, [0, 2, 4, 5, 8, 9], [0, 2, 4, 5, 8, 9]⟩,
  ⟨6, 1, 1, [1, 2, 4, 5, 8, 9], [0, 2, 4, 5, 14, 15]⟩,
  ⟨6, 1, 1, [2, 3, 4, 5, 8, 9], [0, 1, 6, 7, 10, 11]⟩
]

/-- Group `4` of `modelsShard5_c4`: entries `3689` to `3692` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g4 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 2, 6, 8, 9], [0, 1, 2, 6, 8, 9]⟩,
  ⟨6, 1, 1, [0, 2, 3, 6, 8, 9], [0, 2, 3, 6, 8, 9]⟩,
  ⟨6, 1, 1, [0, 1, 4, 6, 8, 9], [0, 1, 4, 6, 8, 9]⟩,
  ⟨6, 1, 1, [1, 2, 4, 6, 8, 9], [0, 2, 4, 7, 14, 15]⟩
]

/-- Group `5` of `modelsShard5_c4`: entries `3693` to `3696` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g5 : List ModelSpec := [
  ⟨6, 1, 1, [0, 3, 4, 6, 8, 9], [0, 2, 5, 6, 15, 14]⟩,
  ⟨6, 1, 1, [0, 1, 5, 6, 8, 9], [0, 1, 4, 6, 15, 14]⟩,
  ⟨6, 1, 1, [0, 2, 5, 6, 8, 9], [0, 2, 5, 6, 8, 9]⟩,
  ⟨6, 1, 1, [1, 3, 5, 6, 8, 9], [0, 2, 4, 7, 9, 8]⟩
]

/-- Group `6` of `modelsShard5_c4`: entries `3697` to `3700` of `enumMode1Models` (`4` models). -/
def modelsShard5_c4_g6 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 6, 7, 8, 9], [0, 1, 6, 7, 8, 9]⟩,
  ⟨6, 1, 1, [0, 1, 2, 3, 8, 10], [0, 1, 2, 3, 8, 10]⟩,
  ⟨6, 1, 1, [0, 1, 4, 5, 8, 10], [0, 1, 4, 5, 8, 10]⟩,
  ⟨6, 1, 1, [0, 2, 4, 5, 8, 10], [0, 2, 4, 5, 8, 10]⟩
]

/-- Group `7` of `modelsShard5_c4`: entry `3701` of `enumMode1Models` (`1` model). -/
def modelsShard5_c4_g7 : List ModelSpec := [
  ⟨6, 1, 1, [1, 2, 4, 5, 8, 10], [0, 2, 4, 5, 14, 13]⟩
]

/-- Chunk `4` of `modelsShard5`: entries `3673` to `3701` of `enumMode1Models` (`29` models), in the `8` groups `modelsShard5_c4_g0 ++ … ++ modelsShard5_c4_g7`.
The theorem `certsShard5_c4_ok` in `Cert5/Part3.lean` checks it with `checkModelList`. -/
def modelsShard5_c4 : List ModelSpec :=
  modelsShard5_c4_g0 ++ modelsShard5_c4_g1 ++ modelsShard5_c4_g2 ++ modelsShard5_c4_g3 ++ modelsShard5_c4_g4 ++ modelsShard5_c4_g5 ++ modelsShard5_c4_g6 ++ modelsShard5_c4_g7

/-- Group `0` of `modelsShard5_c5`: entries `3702` to `3705` of `enumMode1Models` (`4` models). -/
def modelsShard5_c5_g0 : List ModelSpec := [
  ⟨6, 1, 1, [0, 3, 4, 5, 8, 10], [0, 2, 5, 4, 15, 12]⟩,
  ⟨6, 1, 1, [2, 3, 4, 5, 8, 10], [0, 1, 6, 7, 10, 8]⟩,
  ⟨6, 1, 1, [0, 2, 4, 6, 8, 10], [0, 2, 4, 6, 8, 10]⟩,
  ⟨6, 1, 1, [0, 4, 5, 6, 8, 10], [0, 4, 5, 6, 8, 10]⟩
]

/-- Group `1` of `modelsShard5_c5`: entries `3706` to `3709` of `enumMode1Models` (`4` models). -/
def modelsShard5_c5_g1 : List ModelSpec := [
  ⟨6, 1, 1, [0, 4, 5, 7, 8, 10], [0, 4, 5, 7, 8, 10]⟩,
  ⟨6, 1, 1, [2, 4, 5, 7, 8, 10], [0, 4, 11, 6, 12, 1]⟩,
  ⟨6, 1, 1, [4, 5, 6, 7, 8, 10], [0, 1, 2, 3, 12, 14]⟩,
  ⟨6, 1, 1, [0, 1, 3, 8, 9, 10], [0, 1, 2, 15, 14, 12]⟩
]

/-- Group `2` of `modelsShard5_c5`: entries `3710` to `3713` of `enumMode1Models` (`4` models). -/
def modelsShard5_c5_g2 : List ModelSpec := [
  ⟨6, 1, 1, [0, 1, 5, 8, 9, 10], [0, 1, 4, 15, 14, 12]⟩,
  ⟨6, 1, 1, [0, 2, 5, 8, 9, 10], [0, 2, 5, 8, 9, 10]⟩,
  ⟨6, 1, 1, [1, 2, 5, 8, 9, 10], [0, 2, 5, 14, 15, 13]⟩,
  ⟨6, 1, 1, [0, 1, 4, 5, 8, 12], [0, 1, 4, 5, 8, 12]⟩
]

/-- Group `3` of `modelsShard5_c5`: entries `3714` to `3717` of `enumMode1Models` (`4` models). -/
def modelsShard5_c5_g3 : List ModelSpec := [
  ⟨6, 1, 1, [0, 2, 3, 6, 8, 12], [0, 2, 3, 6, 8, 12]⟩,
  ⟨6, 1, 1, [2, 3, 6, 7, 8, 12], [0, 1, 4, 5, 10, 14]⟩,
  ⟨6, 1, 1, [0, 1, 6, 8, 9, 12], [0, 1, 6, 8, 9, 12]⟩,
  ⟨6, 1, 1, [0, 2, 6, 8, 9, 12], [0, 2, 4, 10, 5, 12]⟩
]

/-- Group `4` of `modelsShard5_c5`: entries `3718` to `3721` of `enumMode1Models` (`4` models). -/
def modelsShard5_c5_g4 : List ModelSpec := [
  ⟨6, 1, 1, [1, 2, 3, 6, 10, 12], [0, 2, 3, 7, 13, 11]⟩,
  ⟨6, 1, 1, [2, 5, 8, 9, 10, 12], [0, 2, 1, 13, 10, 4]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 4, 5, 8], [0, 1, 2, 3, 4, 5, 8]⟩
]

/-- Chunk `5` of `modelsShard5`: entries `3702` to `3721` of `enumMode1Models` (`20` models), in the `5` groups `modelsShard5_c5_g0 ++ … ++ modelsShard5_c5_g4`.
The theorem `certsShard5_c5_ok` in `Cert5/Part3.lean` checks it with `checkModelList`. -/
def modelsShard5_c5 : List ModelSpec :=
  modelsShard5_c5_g0 ++ modelsShard5_c5_g1 ++ modelsShard5_c5_g2 ++ modelsShard5_c5_g3 ++ modelsShard5_c5_g4

/-- Group `0` of `modelsShard5_c6`: entries `3722` to `3725` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g0 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 2, 3, 4, 6, 8], [0, 1, 2, 3, 4, 6, 8]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 5, 6, 8], [0, 1, 2, 3, 5, 6, 8]⟩,
  ⟨7, 1, 1, [0, 1, 2, 4, 5, 6, 8], [0, 1, 2, 4, 5, 6, 8]⟩,
  ⟨7, 1, 1, [0, 1, 3, 4, 5, 6, 8], [0, 1, 2, 5, 4, 6, 15]⟩
]

/-- Group `1` of `modelsShard5_c6`: entries `3726` to `3729` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g1 : List ModelSpec := [
  ⟨7, 1, 1, [0, 2, 3, 4, 5, 6, 8], [0, 2, 3, 4, 5, 6, 8]⟩,
  ⟨7, 1, 1, [1, 2, 3, 4, 5, 6, 8], [0, 2, 3, 4, 5, 7, 14]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 4, 7, 8], [0, 1, 2, 3, 4, 7, 8]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 5, 7, 8], [0, 1, 2, 3, 5, 7, 8]⟩
]

/-- Group `2` of `modelsShard5_c6`: entries `3730` to `3733` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g2 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 2, 4, 5, 7, 8], [0, 1, 2, 4, 5, 7, 8]⟩,
  ⟨7, 1, 1, [0, 1, 3, 4, 5, 7, 8], [0, 1, 2, 5, 4, 7, 15]⟩,
  ⟨7, 1, 1, [0, 2, 3, 4, 5, 7, 8], [0, 2, 3, 4, 5, 7, 8]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 6, 7, 8], [0, 1, 2, 3, 6, 7, 8]⟩
]

/-- Group `3` of `modelsShard5_c6`: entries `3734` to `3737` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g3 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 2, 4, 6, 7, 8], [0, 1, 2, 4, 6, 7, 8]⟩,
  ⟨7, 1, 1, [0, 1, 3, 4, 6, 7, 8], [0, 1, 2, 5, 6, 7, 15]⟩,
  ⟨7, 1, 1, [0, 1, 3, 5, 6, 7, 8], [0, 1, 2, 4, 6, 7, 15]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 4, 8, 9], [0, 1, 2, 3, 4, 8, 9]⟩
]

/-- Group `4` of `modelsShard5_c6`: entries `3738` to `3741` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g4 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 2, 4, 5, 8, 9], [0, 1, 2, 4, 5, 8, 9]⟩,
  ⟨7, 1, 1, [0, 2, 3, 4, 5, 8, 9], [0, 2, 3, 4, 5, 8, 9]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 6, 8, 9], [0, 1, 2, 3, 6, 8, 9]⟩,
  ⟨7, 1, 1, [0, 1, 2, 4, 6, 8, 9], [0, 1, 2, 4, 6, 8, 9]⟩
]

/-- Group `5` of `modelsShard5_c6`: entries `3742` to `3745` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g5 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 3, 4, 6, 8, 9], [0, 1, 2, 5, 6, 15, 14]⟩,
  ⟨7, 1, 1, [0, 2, 3, 4, 6, 8, 9], [0, 2, 3, 4, 6, 8, 9]⟩,
  ⟨7, 1, 1, [1, 2, 3, 4, 6, 8, 9], [0, 2, 3, 4, 7, 14, 15]⟩,
  ⟨7, 1, 1, [0, 1, 2, 5, 6, 8, 9], [0, 1, 2, 5, 6, 8, 9]⟩
]

/-- Group `6` of `modelsShard5_c6`: entries `3746` to `3749` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g6 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 3, 5, 6, 8, 9], [0, 1, 2, 4, 6, 15, 14]⟩,
  ⟨7, 1, 1, [0, 2, 3, 5, 6, 8, 9], [0, 2, 3, 5, 6, 8, 9]⟩,
  ⟨7, 1, 1, [1, 2, 3, 5, 6, 8, 9], [0, 2, 3, 5, 7, 14, 15]⟩,
  ⟨7, 1, 1, [0, 1, 4, 5, 6, 8, 9], [0, 1, 4, 5, 6, 8, 9]⟩
]

/-- Group `7` of `modelsShard5_c6`: entries `3750` to `3753` of `enumMode1Models` (`4` models). -/
def modelsShard5_c6_g7 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 2, 6, 7, 8, 9], [0, 1, 2, 6, 7, 8, 9]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 4, 8, 10], [0, 1, 2, 3, 4, 8, 10]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 5, 8, 10], [0, 1, 2, 3, 5, 8, 10]⟩,
  ⟨7, 1, 1, [0, 1, 2, 4, 5, 8, 10], [0, 1, 2, 4, 5, 8, 10]⟩
]

/-- Chunk `6` of `modelsShard5`: entries `3722` to `3753` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c6_g0 ++ … ++ modelsShard5_c6_g7`.
The theorem `certsShard5_c6_ok` in `Cert5/Part4.lean` checks it with `checkModelList`. -/
def modelsShard5_c6 : List ModelSpec :=
  modelsShard5_c6_g0 ++ modelsShard5_c6_g1 ++ modelsShard5_c6_g2 ++ modelsShard5_c6_g3 ++ modelsShard5_c6_g4 ++ modelsShard5_c6_g5 ++ modelsShard5_c6_g6 ++ modelsShard5_c6_g7

/-- Group `0` of `modelsShard5_c7`: entries `3754` to `3757` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g0 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 3, 4, 5, 8, 10], [0, 1, 2, 5, 4, 15, 12]⟩,
  ⟨7, 1, 1, [0, 2, 3, 4, 5, 8, 10], [0, 2, 3, 4, 5, 8, 10]⟩,
  ⟨7, 1, 1, [1, 2, 3, 4, 5, 8, 10], [0, 2, 3, 4, 5, 14, 13]⟩,
  ⟨7, 1, 1, [0, 1, 2, 4, 6, 8, 10], [0, 1, 2, 4, 6, 8, 10]⟩
]

/-- Group `1` of `modelsShard5_c7`: entries `3758` to `3761` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g1 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 3, 5, 6, 8, 10], [0, 1, 2, 4, 6, 15, 12]⟩,
  ⟨7, 1, 1, [1, 2, 3, 5, 6, 8, 10], [0, 2, 3, 5, 7, 14, 13]⟩,
  ⟨7, 1, 1, [0, 1, 4, 5, 6, 8, 10], [0, 1, 4, 5, 6, 8, 10]⟩,
  ⟨7, 1, 1, [0, 2, 4, 5, 6, 8, 10], [0, 2, 4, 5, 6, 8, 10]⟩
]

/-- Group `2` of `modelsShard5_c7`: entries `3762` to `3765` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g2 : List ModelSpec := [
  ⟨7, 1, 1, [0, 3, 4, 5, 6, 8, 10], [0, 2, 5, 4, 6, 15, 12]⟩,
  ⟨7, 1, 1, [2, 3, 4, 5, 6, 8, 10], [0, 1, 6, 7, 4, 10, 8]⟩,
  ⟨7, 1, 1, [0, 1, 4, 5, 7, 8, 10], [0, 1, 4, 5, 7, 8, 10]⟩,
  ⟨7, 1, 1, [0, 2, 4, 5, 7, 8, 10], [0, 2, 4, 5, 7, 8, 10]⟩
]

/-- Group `3` of `modelsShard5_c7`: entries `3766` to `3769` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g3 : List ModelSpec := [
  ⟨7, 1, 1, [1, 2, 4, 5, 7, 8, 10], [0, 2, 4, 5, 6, 14, 13]⟩,
  ⟨7, 1, 1, [0, 3, 4, 5, 7, 8, 10], [0, 2, 5, 4, 7, 15, 12]⟩,
  ⟨7, 1, 1, [2, 3, 4, 5, 7, 8, 10], [0, 1, 6, 7, 4, 12, 15]⟩,
  ⟨7, 1, 1, [0, 4, 5, 6, 7, 8, 10], [0, 4, 5, 6, 7, 8, 10]⟩
]

/-- Group `4` of `modelsShard5_c7`: entries `3770` to `3773` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g4 : List ModelSpec := [
  ⟨7, 1, 1, [1, 4, 5, 6, 7, 8, 10], [0, 4, 5, 7, 6, 14, 13]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 8, 9, 10], [0, 1, 2, 3, 8, 9, 10]⟩,
  ⟨7, 1, 1, [0, 1, 3, 4, 8, 9, 10], [0, 1, 2, 5, 15, 14, 12]⟩,
  ⟨7, 1, 1, [0, 1, 2, 5, 8, 9, 10], [0, 1, 2, 5, 8, 9, 10]⟩
]

/-- Group `5` of `modelsShard5_c7`: entries `3774` to `3777` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g5 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 3, 5, 8, 9, 10], [0, 1, 2, 4, 15, 14, 12]⟩,
  ⟨7, 1, 1, [0, 2, 3, 5, 8, 9, 10], [0, 2, 3, 5, 8, 9, 10]⟩,
  ⟨7, 1, 1, [1, 2, 3, 5, 8, 9, 10], [0, 2, 3, 5, 14, 15, 13]⟩,
  ⟨7, 1, 1, [0, 1, 4, 5, 8, 9, 10], [0, 1, 4, 5, 8, 9, 10]⟩
]

/-- Group `6` of `modelsShard5_c7`: entries `3778` to `3781` of `enumMode1Models` (`4` models). -/
def modelsShard5_c7_g6 : List ModelSpec := [
  ⟨7, 1, 1, [0, 2, 4, 5, 8, 9, 10], [0, 2, 4, 5, 8, 9, 10]⟩,
  ⟨7, 1, 1, [1, 2, 4, 5, 8, 9, 10], [0, 2, 4, 5, 14, 15, 13]⟩,
  ⟨7, 1, 1, [0, 1, 2, 6, 8, 9, 10], [0, 1, 2, 6, 8, 9, 10]⟩,
  ⟨7, 1, 1, [0, 2, 3, 6, 8, 9, 10], [0, 2, 3, 6, 8, 9, 10]⟩
]

/-- Group `7` of `modelsShard5_c7`: entries `3782` to `3783` of `enumMode1Models` (`2` models). -/
def modelsShard5_c7_g7 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 4, 6, 8, 9, 10], [0, 1, 4, 6, 8, 9, 10]⟩,
  ⟨7, 1, 1, [0, 3, 4, 6, 8, 9, 10], [0, 2, 5, 6, 15, 14, 12]⟩
]

/-- Chunk `7` of `modelsShard5`: entries `3754` to `3783` of `enumMode1Models` (`30` models), in the `8` groups `modelsShard5_c7_g0 ++ … ++ modelsShard5_c7_g7`.
The theorem `certsShard5_c7_ok` in `Cert5/Part4.lean` checks it with `checkModelList`. -/
def modelsShard5_c7 : List ModelSpec :=
  modelsShard5_c7_g0 ++ modelsShard5_c7_g1 ++ modelsShard5_c7_g2 ++ modelsShard5_c7_g3 ++ modelsShard5_c7_g4 ++ modelsShard5_c7_g5 ++ modelsShard5_c7_g6 ++ modelsShard5_c7_g7

/-- Group `0` of `modelsShard5_c8`: entries `3784` to `3787` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g0 : List ModelSpec := [
  ⟨7, 1, 1, [0, 1, 5, 6, 8, 9, 10], [0, 1, 4, 6, 15, 14, 12]⟩,
  ⟨7, 1, 1, [0, 1, 5, 7, 8, 9, 10], [0, 1, 4, 7, 15, 14, 12]⟩,
  ⟨7, 1, 1, [1, 2, 5, 7, 8, 9, 10], [0, 2, 5, 6, 14, 15, 13]⟩,
  ⟨7, 1, 1, [0, 1, 6, 7, 8, 9, 10], [0, 1, 6, 7, 8, 9, 10]⟩
]

/-- Group `1` of `modelsShard5_c8`: entries `3788` to `3791` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g1 : List ModelSpec := [
  ⟨7, 1, 1, [0, 3, 4, 8, 9, 10, 11], [0, 2, 5, 15, 14, 12, 13]⟩,
  ⟨7, 1, 1, [0, 1, 2, 4, 5, 8, 12], [0, 1, 2, 4, 5, 8, 12]⟩,
  ⟨7, 1, 1, [0, 1, 3, 4, 5, 8, 12], [0, 1, 2, 5, 4, 15, 10]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 6, 8, 12], [0, 1, 2, 3, 6, 8, 12]⟩
]

/-- Group `2` of `modelsShard5_c8`: entries `3792` to `3795` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g2 : List ModelSpec := [
  ⟨7, 1, 1, [0, 2, 3, 4, 6, 8, 12], [0, 2, 3, 4, 6, 8, 12]⟩,
  ⟨7, 1, 1, [0, 1, 3, 5, 6, 8, 12], [0, 1, 2, 4, 6, 15, 10]⟩,
  ⟨7, 1, 1, [0, 2, 3, 5, 6, 8, 12], [0, 2, 3, 5, 6, 8, 12]⟩,
  ⟨7, 1, 1, [0, 2, 3, 6, 7, 8, 12], [0, 2, 3, 6, 7, 8, 12]⟩
]

/-- Group `3` of `modelsShard5_c8`: entries `3796` to `3799` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g3 : List ModelSpec := [
  ⟨7, 1, 1, [1, 2, 3, 6, 7, 8, 12], [0, 2, 3, 7, 6, 14, 11]⟩,
  ⟨7, 1, 1, [0, 1, 4, 5, 8, 9, 12], [0, 1, 4, 5, 8, 9, 12]⟩,
  ⟨7, 1, 1, [0, 1, 2, 6, 8, 9, 12], [0, 1, 2, 6, 8, 9, 12]⟩,
  ⟨7, 1, 1, [0, 1, 3, 6, 8, 9, 12], [0, 1, 2, 6, 15, 14, 10]⟩
]

/-- Group `4` of `modelsShard5_c8`: entries `3800` to `3803` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g4 : List ModelSpec := [
  ⟨7, 1, 1, [0, 2, 3, 6, 8, 9, 12], [0, 2, 3, 6, 8, 9, 12]⟩,
  ⟨7, 1, 1, [0, 1, 4, 6, 8, 9, 12], [0, 1, 4, 6, 8, 9, 12]⟩,
  ⟨7, 1, 1, [0, 2, 4, 6, 8, 9, 12], [0, 2, 4, 6, 8, 9, 12]⟩,
  ⟨7, 1, 1, [0, 2, 5, 6, 8, 9, 12], [0, 2, 5, 6, 8, 9, 12]⟩
]

/-- Group `5` of `modelsShard5_c8`: entries `3804` to `3807` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g5 : List ModelSpec := [
  ⟨7, 1, 1, [0, 2, 3, 4, 5, 10, 12], [0, 2, 3, 4, 5, 10, 12]⟩,
  ⟨7, 1, 1, [0, 1, 2, 3, 6, 10, 12], [0, 1, 2, 3, 6, 10, 12]⟩,
  ⟨7, 1, 1, [1, 2, 3, 4, 6, 10, 12], [0, 2, 3, 4, 7, 13, 11]⟩,
  ⟨7, 1, 1, [0, 2, 5, 8, 9, 10, 12], [0, 2, 5, 8, 9, 10, 12]⟩
]

/-- Group `6` of `modelsShard5_c8`: entries `3808` to `3811` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g6 : List ModelSpec := [
  ⟨7, 1, 1, [1, 2, 5, 8, 9, 10, 12], [0, 2, 5, 14, 15, 13, 11]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8], [0, 1, 2, 3, 4, 5, 6, 8]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8], [0, 1, 2, 3, 4, 5, 7, 8]⟩
]

/-- Group `7` of `modelsShard5_c8`: entries `3812` to `3815` of `enumMode1Models` (`4` models). -/
def modelsShard5_c8_g7 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8], [0, 1, 2, 3, 4, 6, 7, 8]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8], [0, 1, 2, 3, 5, 6, 7, 8]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9], [0, 1, 2, 3, 4, 5, 8, 9]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9], [0, 1, 2, 3, 4, 6, 8, 9]⟩
]

/-- Chunk `8` of `modelsShard5`: entries `3784` to `3815` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c8_g0 ++ … ++ modelsShard5_c8_g7`.
The theorem `certsShard5_c8_ok` in `Cert5/Part5.lean` checks it with `checkModelList`. -/
def modelsShard5_c8 : List ModelSpec :=
  modelsShard5_c8_g0 ++ modelsShard5_c8_g1 ++ modelsShard5_c8_g2 ++ modelsShard5_c8_g3 ++ modelsShard5_c8_g4 ++ modelsShard5_c8_g5 ++ modelsShard5_c8_g6 ++ modelsShard5_c8_g7

/-- Group `0` of `modelsShard5_c9`: entries `3816` to `3819` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g0 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9], [0, 1, 2, 3, 5, 6, 8, 9]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9], [0, 1, 2, 4, 5, 6, 8, 9]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9], [0, 1, 2, 5, 4, 6, 15, 14]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9], [0, 2, 3, 4, 5, 6, 8, 9]⟩
]

/-- Group `1` of `modelsShard5_c9`: entries `3820` to `3823` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g1 : List ModelSpec := [
  ⟨8, 1, 1, [1, 2, 3, 4, 5, 6, 8, 9], [0, 2, 3, 4, 5, 7, 14, 15]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 7, 8, 9], [0, 1, 2, 3, 6, 7, 8, 9]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 6, 7, 8, 9], [0, 1, 2, 4, 6, 7, 8, 9]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 6, 7, 8, 9], [0, 1, 2, 5, 6, 7, 15, 14]⟩
]

/-- Group `2` of `modelsShard5_c9`: entries `3824` to `3827` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g2 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 8, 10], [0, 1, 2, 3, 4, 5, 8, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 6, 8, 10], [0, 1, 2, 3, 4, 6, 8, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 6, 8, 10], [0, 1, 2, 3, 5, 6, 8, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 6, 8, 10], [0, 1, 2, 4, 5, 6, 8, 10]⟩
]

/-- Group `3` of `modelsShard5_c9`: entries `3828` to `3831` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g3 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 6, 8, 10], [0, 1, 2, 5, 4, 6, 15, 12]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 6, 8, 10], [0, 2, 3, 4, 5, 6, 8, 10]⟩,
  ⟨8, 1, 1, [1, 2, 3, 4, 5, 6, 8, 10], [0, 2, 3, 4, 5, 7, 14, 13]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 7, 8, 10], [0, 1, 2, 3, 5, 7, 8, 10]⟩
]

/-- Group `4` of `modelsShard5_c9`: entries `3832` to `3835` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g4 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 7, 8, 10], [0, 1, 2, 4, 5, 7, 8, 10]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 7, 8, 10], [0, 1, 2, 5, 4, 7, 15, 12]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 7, 8, 10], [0, 2, 3, 4, 5, 7, 8, 10]⟩,
  ⟨8, 1, 1, [1, 2, 3, 4, 5, 7, 8, 10], [0, 2, 3, 4, 5, 6, 14, 13]⟩
]

/-- Group `5` of `modelsShard5_c9`: entries `3836` to `3839` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g5 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 4, 5, 6, 7, 8, 10], [0, 1, 4, 5, 6, 7, 8, 10]⟩,
  ⟨8, 1, 1, [0, 2, 4, 5, 6, 7, 8, 10], [0, 2, 4, 5, 6, 7, 8, 10]⟩,
  ⟨8, 1, 1, [1, 2, 4, 5, 6, 7, 8, 10], [0, 2, 4, 5, 7, 6, 14, 13]⟩,
  ⟨8, 1, 1, [1, 3, 4, 5, 6, 7, 8, 10], [0, 2, 5, 4, 7, 6, 9, 11]⟩
]

/-- Group `6` of `modelsShard5_c9`: entries `3840` to `3843` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g6 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 8, 9, 10], [0, 1, 2, 3, 4, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 8, 9, 10], [0, 1, 2, 3, 5, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 8, 9, 10], [0, 1, 2, 4, 5, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 8, 9, 10], [0, 1, 2, 5, 4, 15, 14, 12]⟩
]

/-- Group `7` of `modelsShard5_c9`: entries `3844` to `3847` of `enumMode1Models` (`4` models). -/
def modelsShard5_c9_g7 : List ModelSpec := [
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 8, 9, 10], [0, 2, 3, 4, 5, 8, 9, 10]⟩,
  ⟨8, 1, 1, [1, 2, 3, 4, 5, 8, 9, 10], [0, 2, 3, 4, 5, 14, 15, 13]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 8, 9, 10], [0, 1, 2, 3, 6, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 6, 8, 9, 10], [0, 1, 2, 4, 6, 8, 9, 10]⟩
]

/-- Chunk `9` of `modelsShard5`: entries `3816` to `3847` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c9_g0 ++ … ++ modelsShard5_c9_g7`.
The theorem `certsShard5_c9_ok` in `Cert5/Part5.lean` checks it with `checkModelList`. -/
def modelsShard5_c9 : List ModelSpec :=
  modelsShard5_c9_g0 ++ modelsShard5_c9_g1 ++ modelsShard5_c9_g2 ++ modelsShard5_c9_g3 ++ modelsShard5_c9_g4 ++ modelsShard5_c9_g5 ++ modelsShard5_c9_g6 ++ modelsShard5_c9_g7

/-- Group `0` of `modelsShard5_c10`: entries `3848` to `3851` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g0 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 3, 4, 6, 8, 9, 10], [0, 1, 2, 5, 6, 15, 14, 12]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 6, 8, 9, 10], [0, 2, 3, 4, 6, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 5, 6, 8, 9, 10], [0, 1, 2, 5, 6, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 3, 5, 6, 8, 9, 10], [0, 1, 2, 4, 6, 15, 14, 12]⟩
]

/-- Group `1` of `modelsShard5_c10`: entries `3852` to `3855` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g1 : List ModelSpec := [
  ⟨8, 1, 1, [0, 2, 3, 5, 6, 8, 9, 10], [0, 2, 3, 5, 6, 8, 9, 10]⟩,
  ⟨8, 1, 1, [1, 2, 3, 5, 6, 8, 9, 10], [0, 2, 3, 5, 7, 14, 15, 13]⟩,
  ⟨8, 1, 1, [0, 1, 4, 5, 6, 8, 9, 10], [0, 1, 4, 5, 6, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 7, 8, 9, 10], [0, 1, 2, 5, 7, 15, 14, 12]⟩
]

/-- Group `2` of `modelsShard5_c10`: entries `3856` to `3859` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g2 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 5, 7, 8, 9, 10], [0, 1, 2, 5, 7, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 3, 5, 7, 8, 9, 10], [0, 1, 2, 4, 7, 15, 14, 12]⟩,
  ⟨8, 1, 1, [1, 2, 3, 5, 7, 8, 9, 10], [0, 2, 3, 5, 6, 14, 15, 13]⟩,
  ⟨8, 1, 1, [0, 1, 4, 5, 7, 8, 9, 10], [0, 1, 4, 5, 7, 8, 9, 10]⟩
]

/-- Group `3` of `modelsShard5_c10`: entries `3860` to `3863` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g3 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 6, 7, 8, 9, 10], [0, 1, 2, 6, 7, 8, 9, 10]⟩,
  ⟨8, 1, 1, [0, 1, 3, 6, 7, 8, 9, 10], [0, 1, 2, 6, 7, 15, 14, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 8, 9, 10, 11], [0, 1, 2, 3, 8, 9, 10, 11]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 8, 9, 10, 11], [0, 1, 2, 5, 15, 14, 12, 13]⟩
]

/-- Group `4` of `modelsShard5_c10`: entries `3864` to `3867` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g4 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 4, 5, 8, 9, 10, 11], [0, 1, 4, 5, 8, 9, 10, 11]⟩,
  ⟨8, 1, 1, [1, 2, 4, 5, 8, 9, 10, 11], [0, 2, 4, 5, 14, 15, 13, 12]⟩,
  ⟨8, 1, 1, [2, 3, 4, 5, 8, 9, 10, 11], [0, 1, 6, 7, 10, 11, 8, 9]⟩,
  ⟨8, 1, 1, [1, 2, 4, 6, 8, 9, 10, 11], [0, 2, 4, 7, 14, 15, 13, 12]⟩
]

/-- Group `5` of `modelsShard5_c10`: entries `3868` to `3871` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g5 : List ModelSpec := [
  ⟨8, 1, 1, [1, 3, 4, 6, 8, 9, 10, 11], [0, 2, 5, 7, 9, 8, 11, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 8, 12], [0, 1, 2, 3, 4, 5, 8, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 6, 8, 12], [0, 1, 2, 3, 4, 6, 8, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 6, 8, 12], [0, 1, 2, 3, 5, 6, 8, 12]⟩
]

/-- Group `6` of `modelsShard5_c10`: entries `3872` to `3875` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g6 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 6, 8, 12], [0, 1, 2, 4, 5, 6, 8, 12]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 6, 8, 12], [0, 1, 2, 5, 4, 6, 15, 10]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 6, 8, 12], [0, 2, 3, 4, 5, 6, 8, 12]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 7, 8, 12], [0, 1, 2, 5, 4, 7, 15, 10]⟩
]

/-- Group `7` of `modelsShard5_c10`: entries `3876` to `3879` of `enumMode1Models` (`4` models). -/
def modelsShard5_c10_g7 : List ModelSpec := [
  ⟨8, 1, 1, [1, 2, 3, 4, 5, 7, 8, 12], [0, 2, 3, 4, 5, 6, 14, 11]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 7, 8, 12], [0, 1, 2, 3, 6, 7, 8, 12]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 6, 7, 8, 12], [0, 2, 3, 4, 6, 7, 8, 12]⟩,
  ⟨8, 1, 1, [1, 2, 3, 4, 6, 7, 8, 12], [0, 2, 3, 4, 7, 6, 14, 11]⟩
]

/-- Chunk `10` of `modelsShard5`: entries `3848` to `3879` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c10_g0 ++ … ++ modelsShard5_c10_g7`.
The theorem `certsShard5_c10_ok` in `Cert5/Part6.lean` checks it with `checkModelList`. -/
def modelsShard5_c10 : List ModelSpec :=
  modelsShard5_c10_g0 ++ modelsShard5_c10_g1 ++ modelsShard5_c10_g2 ++ modelsShard5_c10_g3 ++ modelsShard5_c10_g4 ++ modelsShard5_c10_g5 ++ modelsShard5_c10_g6 ++ modelsShard5_c10_g7

/-- Group `0` of `modelsShard5_c11`: entries `3880` to `3883` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g0 : List ModelSpec := [
  ⟨8, 1, 1, [1, 2, 3, 5, 6, 7, 8, 12], [0, 2, 3, 5, 7, 6, 14, 11]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 5, 8, 9, 12], [0, 1, 2, 3, 5, 8, 9, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 8, 9, 12], [0, 1, 2, 4, 5, 8, 9, 12]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 5, 8, 9, 12], [0, 1, 2, 5, 4, 15, 14, 10]⟩
]

/-- Group `1` of `modelsShard5_c11`: entries `3884` to `3887` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g1 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 8, 9, 12], [0, 1, 2, 3, 6, 8, 9, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 6, 8, 9, 12], [0, 1, 2, 4, 6, 8, 9, 12]⟩,
  ⟨8, 1, 1, [0, 1, 3, 4, 6, 8, 9, 12], [0, 1, 2, 5, 6, 15, 14, 10]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 6, 8, 9, 12], [0, 2, 3, 4, 6, 8, 9, 12]⟩
]

/-- Group `2` of `modelsShard5_c11`: entries `3888` to `3891` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g2 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 2, 5, 6, 8, 9, 12], [0, 1, 2, 5, 6, 8, 9, 12]⟩,
  ⟨8, 1, 1, [0, 1, 3, 5, 6, 8, 9, 12], [0, 1, 2, 4, 6, 15, 14, 10]⟩,
  ⟨8, 1, 1, [0, 2, 3, 5, 6, 8, 9, 12], [0, 2, 3, 5, 6, 8, 9, 12]⟩,
  ⟨8, 1, 1, [0, 1, 4, 5, 6, 8, 9, 12], [0, 1, 4, 5, 6, 8, 9, 12]⟩
]

/-- Group `3` of `modelsShard5_c11`: entries `3892` to `3895` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g3 : List ModelSpec := [
  ⟨8, 1, 1, [1, 2, 3, 5, 7, 8, 9, 12], [0, 2, 3, 5, 6, 14, 15, 11]⟩,
  ⟨8, 1, 1, [0, 1, 3, 6, 7, 8, 9, 12], [0, 1, 2, 6, 7, 15, 14, 10]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 5, 10, 12], [0, 1, 2, 3, 4, 5, 10, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 4, 6, 10, 12], [0, 1, 2, 3, 4, 6, 10, 12]⟩
]

/-- Group `4` of `modelsShard5_c11`: entries `3896` to `3899` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g4 : List ModelSpec := [
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 6, 10, 12], [0, 2, 3, 4, 5, 6, 10, 12]⟩,
  ⟨8, 1, 1, [1, 2, 3, 4, 5, 6, 10, 12], [0, 2, 3, 4, 5, 7, 13, 11]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 5, 7, 10, 12], [0, 1, 2, 4, 5, 7, 10, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 7, 10, 12], [0, 1, 2, 3, 6, 7, 10, 12]⟩
]

/-- Group `5` of `modelsShard5_c11`: entries `3900` to `3903` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g5 : List ModelSpec := [
  ⟨8, 1, 1, [0, 2, 3, 4, 5, 8, 10, 12], [0, 2, 3, 4, 5, 8, 10, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 8, 10, 12], [0, 1, 2, 3, 6, 8, 10, 12]⟩,
  ⟨8, 1, 1, [0, 2, 3, 4, 6, 8, 10, 12], [0, 2, 3, 4, 6, 8, 10, 12]⟩,
  ⟨8, 1, 1, [2, 3, 4, 5, 6, 8, 10, 12], [0, 1, 6, 7, 4, 10, 8, 14]⟩
]

/-- Group `6` of `modelsShard5_c11`: entries `3904` to `3907` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g6 : List ModelSpec := [
  ⟨8, 1, 1, [0, 4, 5, 6, 7, 8, 10, 12], [0, 4, 5, 6, 7, 8, 10, 12]⟩,
  ⟨8, 1, 1, [2, 4, 5, 6, 7, 8, 10, 12], [0, 4, 11, 6, 9, 8, 10, 14]⟩,
  ⟨8, 1, 1, [0, 1, 2, 5, 8, 9, 10, 12], [0, 1, 2, 5, 8, 9, 10, 12]⟩,
  ⟨8, 1, 1, [0, 2, 3, 5, 8, 9, 10, 12], [0, 2, 3, 5, 8, 9, 10, 12]⟩
]

/-- Group `7` of `modelsShard5_c11`: entries `3908` to `3911` of `enumMode1Models` (`4` models). -/
def modelsShard5_c11_g7 : List ModelSpec := [
  ⟨8, 1, 1, [1, 2, 3, 5, 8, 9, 10, 12], [0, 2, 3, 5, 14, 15, 13, 11]⟩,
  ⟨8, 1, 1, [0, 2, 4, 5, 8, 9, 10, 12], [0, 2, 4, 5, 8, 9, 10, 12]⟩,
  ⟨8, 1, 1, [1, 2, 4, 5, 8, 9, 10, 12], [0, 2, 4, 5, 14, 15, 13, 11]⟩,
  ⟨8, 1, 1, [0, 2, 3, 6, 8, 9, 10, 12], [0, 2, 3, 6, 8, 9, 10, 12]⟩
]

/-- Chunk `11` of `modelsShard5`: entries `3880` to `3911` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c11_g0 ++ … ++ modelsShard5_c11_g7`.
The theorem `certsShard5_c11_ok` in `Cert5/Part6.lean` checks it with `checkModelList`. -/
def modelsShard5_c11 : List ModelSpec :=
  modelsShard5_c11_g0 ++ modelsShard5_c11_g1 ++ modelsShard5_c11_g2 ++ modelsShard5_c11_g3 ++ modelsShard5_c11_g4 ++ modelsShard5_c11_g5 ++ modelsShard5_c11_g6 ++ modelsShard5_c11_g7

/-- Group `0` of `modelsShard5_c12`: entries `3912` to `3915` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g0 : List ModelSpec := [
  ⟨8, 1, 1, [1, 2, 5, 7, 8, 9, 10, 12], [0, 2, 5, 6, 14, 15, 13, 11]⟩,
  ⟨8, 1, 1, [0, 1, 2, 3, 6, 7, 11, 12], [0, 1, 2, 3, 6, 7, 11, 12]⟩,
  ⟨8, 1, 1, [0, 1, 2, 4, 6, 7, 11, 12], [0, 1, 2, 4, 6, 7, 11, 12]⟩,
  ⟨8, 1, 1, [0, 1, 3, 6, 8, 9, 11, 12], [0, 1, 2, 6, 15, 14, 13, 10]⟩
]

/-- Group `1` of `modelsShard5_c12`: entries `3916` to `3919` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g1 : List ModelSpec := [
  ⟨8, 1, 1, [0, 1, 4, 5, 8, 9, 12, 13], [0, 1, 4, 5, 8, 9, 12, 13]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9], [0, 1, 2, 3, 4, 5, 6, 8, 9]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9], [0, 1, 2, 3, 4, 6, 7, 8, 9]⟩
]

/-- Group `2` of `modelsShard5_c12`: entries `3920` to `3923` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g2 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 10], [0, 1, 2, 3, 4, 5, 6, 8, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 10], [0, 1, 2, 3, 4, 5, 7, 8, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 6, 7, 8, 10], [0, 1, 2, 4, 5, 6, 7, 8, 10]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 6, 7, 8, 10], [0, 1, 2, 5, 4, 6, 7, 15, 12]⟩
]

/-- Group `3` of `modelsShard5_c12`: entries `3924` to `3927` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g3 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 10], [0, 1, 2, 3, 4, 5, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 10], [0, 1, 2, 3, 4, 6, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9, 10], [0, 1, 2, 3, 5, 6, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 10], [0, 1, 2, 4, 5, 6, 8, 9, 10]⟩
]

/-- Group `4` of `modelsShard5_c12`: entries `3928` to `3931` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g4 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9, 10], [0, 1, 2, 5, 4, 6, 15, 14, 12]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 10], [0, 2, 3, 4, 5, 6, 8, 9, 10]⟩,
  ⟨9, 1, 1, [1, 2, 3, 4, 5, 6, 8, 9, 10], [0, 2, 3, 4, 5, 7, 14, 15, 13]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 7, 8, 9, 10], [0, 1, 2, 3, 4, 7, 8, 9, 10]⟩
]

/-- Group `5` of `modelsShard5_c12`: entries `3932` to `3935` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g5 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 7, 8, 9, 10], [0, 1, 2, 3, 5, 7, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 7, 8, 9, 10], [0, 1, 2, 4, 5, 7, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 7, 8, 9, 10], [0, 1, 2, 5, 4, 7, 15, 14, 12]⟩,
  ⟨9, 1, 1, [1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 2, 3, 4, 5, 6, 14, 15, 13]⟩
]

/-- Group `6` of `modelsShard5_c12`: entries `3936` to `3939` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g6 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 6, 7, 8, 9, 10], [0, 1, 2, 3, 6, 7, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 6, 7, 8, 9, 10], [0, 1, 2, 4, 6, 7, 8, 9, 10]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 5, 6, 7, 15, 14, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 5, 6, 7, 8, 9, 10], [0, 1, 2, 5, 6, 7, 8, 9, 10]⟩
]

/-- Group `7` of `modelsShard5_c12`: entries `3940` to `3943` of `enumMode1Models` (`4` models). -/
def modelsShard5_c12_g7 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 8, 9, 10, 11], [0, 1, 2, 3, 4, 8, 9, 10, 11]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 8, 9, 10, 11], [0, 1, 2, 4, 5, 8, 9, 10, 11]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 8, 9, 10, 11], [0, 2, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 6, 8, 9, 10, 11], [0, 1, 2, 4, 6, 8, 9, 10, 11]⟩
]

/-- Chunk `12` of `modelsShard5`: entries `3912` to `3943` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c12_g0 ++ … ++ modelsShard5_c12_g7`.
The theorem `certsShard5_c12_ok` in `Cert5/Part7.lean` checks it with `checkModelList`. -/
def modelsShard5_c12 : List ModelSpec :=
  modelsShard5_c12_g0 ++ modelsShard5_c12_g1 ++ modelsShard5_c12_g2 ++ modelsShard5_c12_g3 ++ modelsShard5_c12_g4 ++ modelsShard5_c12_g5 ++ modelsShard5_c12_g6 ++ modelsShard5_c12_g7

/-- Group `0` of `modelsShard5_c13`: entries `3944` to `3947` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g0 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 3, 4, 6, 8, 9, 10, 11], [0, 1, 2, 5, 6, 15, 14, 12, 13]⟩,
  ⟨9, 1, 1, [0, 1, 2, 5, 6, 8, 9, 10, 11], [0, 1, 2, 5, 6, 8, 9, 10, 11]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 12], [0, 1, 2, 3, 4, 5, 6, 8, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 12], [0, 1, 2, 3, 4, 5, 7, 8, 12]⟩
]

/-- Group `1` of `modelsShard5_c13`: entries `3948` to `3951` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g1 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 12], [0, 1, 2, 3, 4, 6, 7, 8, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 12], [0, 1, 2, 3, 5, 6, 7, 8, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 12], [0, 1, 2, 3, 4, 5, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 12], [0, 1, 2, 3, 4, 6, 8, 9, 12]⟩
]

/-- Group `2` of `modelsShard5_c13`: entries `3952` to `3955` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g2 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9, 12], [0, 1, 2, 3, 5, 6, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 12], [0, 1, 2, 4, 5, 6, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9, 12], [0, 1, 2, 5, 4, 6, 15, 14, 10]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 12], [0, 2, 3, 4, 5, 6, 8, 9, 12]⟩
]

/-- Group `3` of `modelsShard5_c13`: entries `3956` to `3959` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g3 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 7, 8, 9, 12], [0, 1, 2, 3, 5, 7, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 7, 8, 9, 12], [0, 1, 2, 4, 5, 7, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 7, 8, 9, 12], [0, 1, 2, 5, 4, 7, 15, 14, 10]⟩,
  ⟨9, 1, 1, [1, 2, 3, 4, 5, 7, 8, 9, 12], [0, 2, 3, 4, 5, 6, 14, 15, 11]⟩
]

/-- Group `4` of `modelsShard5_c13`: entries `3960` to `3963` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g4 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 6, 7, 8, 9, 12], [0, 1, 2, 3, 6, 7, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 6, 7, 8, 9, 12], [0, 1, 2, 4, 6, 7, 8, 9, 12]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 6, 7, 8, 9, 12], [0, 1, 2, 5, 6, 7, 15, 14, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 5, 6, 7, 8, 9, 12], [0, 1, 2, 5, 6, 7, 8, 9, 12]⟩
]

/-- Group `5` of `modelsShard5_c13`: entries `3964` to `3967` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g5 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 6, 10, 12], [0, 1, 2, 3, 4, 5, 6, 10, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 7, 10, 12], [0, 1, 2, 3, 4, 5, 7, 10, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 7, 10, 12], [0, 1, 2, 3, 4, 6, 7, 10, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 8, 10, 12], [0, 1, 2, 3, 4, 5, 8, 10, 12]⟩
]

/-- Group `6` of `modelsShard5_c13`: entries `3968` to `3971` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g6 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 8, 10, 12], [0, 1, 2, 3, 4, 6, 8, 10, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 6, 8, 10, 12], [0, 1, 2, 3, 5, 6, 8, 10, 12]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 6, 8, 10, 12], [0, 2, 3, 4, 5, 6, 8, 10, 12]⟩,
  ⟨9, 1, 1, [1, 2, 3, 4, 5, 6, 8, 10, 12], [0, 2, 3, 4, 5, 7, 14, 13, 11]⟩
]

/-- Group `7` of `modelsShard5_c13`: entries `3972` to `3975` of `enumMode1Models` (`4` models). -/
def modelsShard5_c13_g7 : List ModelSpec := [
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 7, 8, 10, 12], [0, 2, 3, 4, 5, 7, 8, 10, 12]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 6, 7, 8, 10, 12], [0, 2, 3, 4, 6, 7, 8, 10, 12]⟩,
  ⟨9, 1, 1, [0, 1, 4, 5, 6, 7, 8, 10, 12], [0, 1, 4, 5, 6, 7, 8, 10, 12]⟩,
  ⟨9, 1, 1, [0, 2, 4, 5, 6, 7, 8, 10, 12], [0, 2, 4, 5, 6, 7, 8, 10, 12]⟩
]

/-- Chunk `13` of `modelsShard5`: entries `3944` to `3975` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c13_g0 ++ … ++ modelsShard5_c13_g7`.
The theorem `certsShard5_c13_ok` in `Cert5/Part7.lean` checks it with `checkModelList`. -/
def modelsShard5_c13 : List ModelSpec :=
  modelsShard5_c13_g0 ++ modelsShard5_c13_g1 ++ modelsShard5_c13_g2 ++ modelsShard5_c13_g3 ++ modelsShard5_c13_g4 ++ modelsShard5_c13_g5 ++ modelsShard5_c13_g6 ++ modelsShard5_c13_g7

/-- Group `0` of `modelsShard5_c14`: entries `3976` to `3979` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g0 : List ModelSpec := [
  ⟨9, 1, 1, [1, 2, 4, 5, 6, 7, 8, 10, 12], [0, 2, 4, 5, 7, 6, 14, 13, 11]⟩,
  ⟨9, 1, 1, [2, 3, 4, 5, 6, 7, 8, 10, 12], [0, 1, 6, 7, 4, 5, 10, 8, 14]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 8, 9, 10, 12], [0, 1, 2, 3, 5, 8, 9, 10, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 8, 9, 10, 12], [0, 1, 2, 4, 5, 8, 9, 10, 12]⟩
]

/-- Group `1` of `modelsShard5_c14`: entries `3980` to `3983` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g1 : List ModelSpec := [
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 8, 9, 10, 12], [0, 2, 3, 4, 5, 8, 9, 10, 12]⟩,
  ⟨9, 1, 1, [1, 2, 3, 4, 5, 8, 9, 10, 12], [0, 2, 3, 4, 5, 14, 15, 13, 11]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 6, 8, 9, 10, 12], [0, 1, 2, 3, 6, 8, 9, 10, 12]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 6, 8, 9, 10, 12], [0, 2, 3, 4, 6, 8, 9, 10, 12]⟩
]

/-- Group `2` of `modelsShard5_c14`: entries `3984` to `3987` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g2 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 5, 6, 8, 9, 10, 12], [0, 1, 2, 5, 6, 8, 9, 10, 12]⟩,
  ⟨9, 1, 1, [0, 2, 3, 5, 6, 8, 9, 10, 12], [0, 2, 3, 5, 6, 8, 9, 10, 12]⟩,
  ⟨9, 1, 1, [1, 2, 3, 5, 6, 8, 9, 10, 12], [0, 2, 3, 5, 7, 14, 15, 13, 11]⟩,
  ⟨9, 1, 1, [0, 1, 2, 5, 7, 8, 9, 10, 12], [0, 1, 2, 5, 7, 8, 9, 10, 12]⟩
]

/-- Group `3` of `modelsShard5_c14`: entries `3988` to `3991` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g3 : List ModelSpec := [
  ⟨9, 1, 1, [1, 2, 3, 5, 7, 8, 9, 10, 12], [0, 2, 3, 5, 6, 14, 15, 13, 11]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 7, 11, 12], [0, 1, 2, 3, 4, 6, 7, 11, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 6, 7, 11, 12], [0, 1, 2, 3, 5, 6, 7, 11, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 5, 8, 11, 12], [0, 1, 2, 3, 4, 5, 8, 11, 12]⟩
]

/-- Group `4` of `modelsShard5_c14`: entries `3992` to `3995` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g4 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 2, 3, 4, 6, 8, 11, 12], [0, 1, 2, 3, 4, 6, 8, 11, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 5, 7, 8, 11, 12], [0, 1, 2, 3, 5, 7, 8, 11, 12]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 7, 8, 11, 12], [0, 1, 2, 5, 4, 7, 15, 13, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 6, 7, 8, 11, 12], [0, 1, 2, 3, 6, 7, 8, 11, 12]⟩
]

/-- Group `5` of `modelsShard5_c14`: entries `3996` to `3999` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g5 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 3, 4, 5, 8, 9, 11, 12], [0, 1, 2, 5, 4, 15, 14, 13, 10]⟩,
  ⟨9, 1, 1, [0, 1, 2, 3, 6, 8, 9, 11, 12], [0, 1, 2, 3, 6, 8, 9, 11, 12]⟩,
  ⟨9, 1, 1, [0, 1, 3, 4, 6, 8, 9, 11, 12], [0, 1, 2, 5, 6, 15, 14, 13, 10]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 6, 8, 9, 11, 12], [0, 2, 3, 4, 6, 8, 9, 11, 12]⟩
]

/-- Group `6` of `modelsShard5_c14`: entries `4000` to `4003` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g6 : List ModelSpec := [
  ⟨9, 1, 1, [0, 1, 3, 5, 6, 8, 9, 11, 12], [0, 1, 2, 4, 6, 15, 14, 13, 10]⟩,
  ⟨9, 1, 1, [0, 1, 3, 6, 7, 8, 9, 11, 12], [0, 1, 2, 6, 7, 15, 14, 13, 10]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 6, 10, 11, 12], [0, 2, 3, 4, 5, 6, 10, 11, 12]⟩,
  ⟨9, 1, 1, [0, 2, 3, 4, 5, 8, 10, 11, 12], [0, 2, 3, 4, 5, 8, 10, 11, 12]⟩
]

/-- Group `7` of `modelsShard5_c14`: entries `4004` to `4007` of `enumMode1Models` (`4` models). -/
def modelsShard5_c14_g7 : List ModelSpec := [
  ⟨9, 1, 1, [0, 2, 3, 6, 7, 8, 10, 11, 12], [0, 2, 3, 6, 7, 8, 10, 11, 12]⟩,
  ⟨9, 1, 1, [0, 1, 2, 4, 5, 8, 9, 12, 13], [0, 1, 2, 4, 5, 8, 9, 12, 13]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10]⟩
]

/-- Chunk `14` of `modelsShard5`: entries `3976` to `4007` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c14_g0 ++ … ++ modelsShard5_c14_g7`.
The theorem `certsShard5_c14_ok` in `Cert5/Part8.lean` checks it with `checkModelList`. -/
def modelsShard5_c14 : List ModelSpec :=
  modelsShard5_c14_g0 ++ modelsShard5_c14_g1 ++ modelsShard5_c14_g2 ++ modelsShard5_c14_g3 ++ modelsShard5_c14_g4 ++ modelsShard5_c14_g5 ++ modelsShard5_c14_g6 ++ modelsShard5_c14_g7

/-- Group `0` of `modelsShard5_c15`: entries `4008` to `4011` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g0 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10]⟩
]

/-- Group `1` of `modelsShard5_c15`: entries `4012` to `4015` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g1 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9, 10, 11], [0, 1, 2, 3, 5, 6, 8, 9, 10, 11]⟩,
  ⟨10, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 10, 11], [0, 1, 2, 4, 5, 6, 8, 9, 10, 11]⟩
]

/-- Group `2` of `modelsShard5_c15`: entries `4016` to `4019` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g2 : List ModelSpec := [
  ⟨10, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 2, 3, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨10, 1, 1, [1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 2, 3, 4, 5, 7, 14, 15, 13, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 12]⟩
]

/-- Group `3` of `modelsShard5_c15`: entries `4020` to `4023` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g3 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 9, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 12], [0, 1, 2, 3, 4, 6, 7, 8, 9, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 9, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 12]⟩
]

/-- Group `4` of `modelsShard5_c15`: entries `4024` to `4027` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g4 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 10, 12], [0, 1, 2, 3, 4, 5, 6, 8, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12], [0, 1, 2, 3, 4, 6, 7, 8, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 4, 5, 6, 7, 8, 10, 12], [0, 1, 2, 4, 5, 6, 7, 8, 10, 12]⟩
]

/-- Group `5` of `modelsShard5_c15`: entries `4028` to `4031` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g5 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 3, 4, 5, 6, 7, 8, 10, 12], [0, 1, 2, 5, 4, 6, 7, 15, 12, 10]⟩,
  ⟨10, 1, 1, [0, 2, 3, 4, 5, 6, 7, 8, 10, 12], [0, 2, 3, 4, 5, 6, 7, 8, 10, 12]⟩,
  ⟨10, 1, 1, [1, 2, 3, 4, 5, 6, 7, 8, 10, 12], [0, 2, 3, 4, 5, 7, 6, 14, 13, 11]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12]⟩
]

/-- Group `6` of `modelsShard5_c15`: entries `4032` to `4035` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g6 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 10, 12], [0, 1, 2, 3, 4, 6, 8, 9, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9, 10, 12], [0, 1, 2, 3, 5, 6, 8, 9, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 10, 12], [0, 1, 2, 4, 5, 6, 8, 9, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9, 10, 12], [0, 1, 2, 5, 4, 6, 15, 14, 12, 10]⟩
]

/-- Group `7` of `modelsShard5_c15`: entries `4036` to `4039` of `enumMode1Models` (`4` models). -/
def modelsShard5_c15_g7 : List ModelSpec := [
  ⟨10, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 10, 12], [0, 2, 3, 4, 5, 6, 8, 9, 10, 12]⟩,
  ⟨10, 1, 1, [1, 2, 3, 4, 5, 6, 8, 9, 10, 12], [0, 2, 3, 4, 5, 7, 14, 15, 13, 11]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 7, 8, 9, 10, 12], [0, 1, 2, 3, 5, 7, 8, 9, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 4, 5, 7, 8, 9, 10, 12], [0, 1, 2, 4, 5, 7, 8, 9, 10, 12]⟩
]

/-- Chunk `15` of `modelsShard5`: entries `4008` to `4039` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c15_g0 ++ … ++ modelsShard5_c15_g7`.
The theorem `certsShard5_c15_ok` in `Cert5/Part8.lean` checks it with `checkModelList`. -/
def modelsShard5_c15 : List ModelSpec :=
  modelsShard5_c15_g0 ++ modelsShard5_c15_g1 ++ modelsShard5_c15_g2 ++ modelsShard5_c15_g3 ++ modelsShard5_c15_g4 ++ modelsShard5_c15_g5 ++ modelsShard5_c15_g6 ++ modelsShard5_c15_g7

/-- Group `0` of `modelsShard5_c16`: entries `4040` to `4043` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g0 : List ModelSpec := [
  ⟨10, 1, 1, [1, 2, 3, 4, 5, 7, 8, 9, 10, 12], [0, 2, 3, 4, 5, 6, 14, 15, 13, 11]⟩,
  ⟨10, 1, 1, [0, 1, 3, 4, 6, 7, 8, 9, 10, 12], [0, 1, 2, 5, 6, 7, 15, 14, 12, 10]⟩,
  ⟨10, 1, 1, [0, 1, 2, 5, 6, 7, 8, 9, 10, 12], [0, 1, 2, 5, 6, 7, 8, 9, 10, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 11, 12]⟩
]

/-- Group `1` of `modelsShard5_c16`: entries `4044` to `4047` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g1 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 11, 12]⟩
]

/-- Group `2` of `modelsShard5_c16`: entries `4048` to `4051` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g2 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 3, 4, 5, 6, 7, 8, 11, 12], [0, 1, 2, 5, 4, 6, 7, 15, 13, 10]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 8, 9, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 11, 12], [0, 1, 2, 3, 4, 6, 8, 9, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9, 11, 12], [0, 1, 2, 3, 5, 6, 8, 9, 11, 12]⟩
]

/-- Group `3` of `modelsShard5_c16`: entries `4052` to `4055` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g3 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9, 11, 12], [0, 1, 2, 5, 4, 6, 15, 14, 13, 10]⟩,
  ⟨10, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 11, 12], [0, 2, 3, 4, 5, 6, 8, 9, 11, 12]⟩,
  ⟨10, 1, 1, [1, 2, 3, 4, 5, 7, 8, 9, 11, 12], [0, 2, 3, 4, 5, 6, 14, 15, 12, 11]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 6, 7, 8, 9, 11, 12]⟩
]

/-- Group `4` of `modelsShard5_c16`: entries `4056` to `4059` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g4 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 4, 6, 7, 8, 9, 11, 12], [0, 1, 2, 4, 6, 7, 8, 9, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 3, 4, 6, 7, 8, 9, 11, 12], [0, 1, 2, 5, 6, 7, 15, 14, 13, 10]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 6, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard5_c16`: entries `4060` to `4063` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g5 : List ModelSpec := [
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 8, 10, 11, 12], [0, 1, 2, 3, 4, 5, 8, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 6, 8, 10, 11, 12], [0, 1, 2, 3, 4, 6, 8, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 2, 3, 4, 5, 6, 8, 10, 11, 12], [0, 2, 3, 4, 5, 6, 8, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 6, 7, 8, 10, 11, 12], [0, 1, 2, 3, 6, 7, 8, 10, 11, 12]⟩
]

/-- Group `6` of `modelsShard5_c16`: entries `4064` to `4067` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g6 : List ModelSpec := [
  ⟨10, 1, 1, [0, 2, 3, 4, 6, 7, 8, 10, 11, 12], [0, 2, 3, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 2, 3, 5, 6, 7, 8, 10, 11, 12], [0, 2, 3, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 5, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 8, 9, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 6, 8, 9, 10, 11, 12]⟩
]

/-- Group `7` of `modelsShard5_c16`: entries `4068` to `4071` of `enumMode1Models` (`4` models). -/
def modelsShard5_c16_g7 : List ModelSpec := [
  ⟨10, 1, 1, [0, 2, 3, 4, 6, 8, 9, 10, 11, 12], [0, 2, 3, 4, 6, 8, 9, 10, 11, 12]⟩,
  ⟨10, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 8, 9, 12, 13]⟩,
  ⟨10, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 12, 13], [0, 1, 2, 4, 5, 6, 8, 9, 12, 13]⟩,
  ⟨10, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9, 12, 13], [0, 1, 2, 5, 4, 6, 15, 14, 10, 11]⟩
]

/-- Chunk `16` of `modelsShard5`: entries `4040` to `4071` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c16_g0 ++ … ++ modelsShard5_c16_g7`.
The theorem `certsShard5_c16_ok` in `Cert5/Part9.lean` checks it with `checkModelList`. -/
def modelsShard5_c16 : List ModelSpec :=
  modelsShard5_c16_g0 ++ modelsShard5_c16_g1 ++ modelsShard5_c16_g2 ++ modelsShard5_c16_g3 ++ modelsShard5_c16_g4 ++ modelsShard5_c16_g5 ++ modelsShard5_c16_g6 ++ modelsShard5_c16_g7

/-- Group `0` of `modelsShard5_c17`: entries `4072` to `4075` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g0 : List ModelSpec := [
  ⟨10, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 12, 13], [0, 2, 3, 4, 5, 6, 8, 9, 12, 13]⟩,
  ⟨10, 1, 1, [2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 6, 7, 4, 5, 10, 8, 14, 15]⟩,
  ⟨10, 1, 1, [0, 1, 2, 4, 5, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 8, 9, 10, 12, 13]⟩,
  ⟨10, 1, 1, [0, 1, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 4, 5, 7, 8, 9, 10, 12, 13]⟩
]

/-- Group `1` of `modelsShard5_c17`: entries `4076` to `4079` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g1 : List ModelSpec := [
  ⟨10, 1, 1, [1, 2, 4, 6, 8, 9, 10, 11, 12, 13], [0, 2, 4, 7, 14, 15, 13, 12, 11, 10]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12]⟩
]

/-- Group `2` of `modelsShard5_c17`: entries `4080` to `4083` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g2 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12]⟩
]

/-- Group `3` of `modelsShard5_c17`: entries `4084` to `4087` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g3 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12]⟩
]

/-- Group `4` of `modelsShard5_c17`: entries `4088` to `4091` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g4 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard5_c17`: entries `4092` to `4095` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g5 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 2, 5, 4, 6, 7, 15, 12, 13, 10]⟩
]

/-- Group `6` of `modelsShard5_c17`: entries `4096` to `4099` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g6 : List ModelSpec := [
  ⟨11, 1, 1, [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12]⟩
]

/-- Group `7` of `modelsShard5_c17`: entries `4100` to `4103` of `enumMode1Models` (`4` models). -/
def modelsShard5_c17_g7 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12], [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12], [0, 1, 2, 5, 4, 6, 15, 14, 12, 13, 10]⟩,
  ⟨11, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], [0, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 12]⟩
]

/-- Chunk `17` of `modelsShard5`: entries `4072` to `4103` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c17_g0 ++ … ++ modelsShard5_c17_g7`.
The theorem `certsShard5_c17_ok` in `Cert5/Part9.lean` checks it with `checkModelList`. -/
def modelsShard5_c17 : List ModelSpec :=
  modelsShard5_c17_g0 ++ modelsShard5_c17_g1 ++ modelsShard5_c17_g2 ++ modelsShard5_c17_g3 ++ modelsShard5_c17_g4 ++ modelsShard5_c17_g5 ++ modelsShard5_c17_g6 ++ modelsShard5_c17_g7

/-- Group `0` of `modelsShard5_c18`: entries `4104` to `4107` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g0 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 5, 6, 7, 15, 14, 12, 13, 10]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 13]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13]⟩,
  ⟨11, 1, 1, [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13]⟩
]

/-- Group `1` of `modelsShard5_c18`: entries `4108` to `4111` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g1 : List ModelSpec := [
  ⟨11, 1, 1, [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 2, 3, 4, 5, 7, 6, 14, 13, 11, 10]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 13]⟩,
  ⟨11, 1, 1, [0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13]⟩,
  ⟨11, 1, 1, [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 4, 5, 7, 8, 9, 10, 12, 13]⟩
]

/-- Group `2` of `modelsShard5_c18`: entries `4112` to `4115` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g2 : List ModelSpec := [
  ⟨11, 1, 1, [0, 1, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 5, 4, 7, 15, 14, 12, 10, 11]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 6, 7, 8, 9, 10, 12, 13]⟩,
  ⟨11, 1, 1, [0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 13], [0, 1, 2, 4, 6, 8, 9, 10, 11, 12, 13]⟩,
  ⟨11, 1, 1, [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14], [0, 1, 2, 3, 4, 5, 7, 9, 10, 12, 14]⟩
]

/-- Group `3` of `modelsShard5_c18`: entries `4116` to `4119` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g3 : List ModelSpec := [
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩
]

/-- Group `4` of `modelsShard5_c18`: entries `4120` to `4123` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g4 : List ModelSpec := [
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12]⟩
]

/-- Group `5` of `modelsShard5_c18`: entries `4124` to `4127` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g5 : List ModelSpec := [
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13]⟩
]

/-- Group `6` of `modelsShard5_c18`: entries `4128` to `4131` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g6 : List ModelSpec := [
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13]⟩
]

/-- Group `7` of `modelsShard5_c18`: entries `4132` to `4135` of `enumMode1Models` (`4` models). -/
def modelsShard5_c18_g7 : List ModelSpec := [
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13], [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14]⟩
]

/-- Chunk `18` of `modelsShard5`: entries `4104` to `4135` of `enumMode1Models` (`32` models), in the `8` groups `modelsShard5_c18_g0 ++ … ++ modelsShard5_c18_g7`.
The theorem `certsShard5_c18_ok` in `Cert5/Part10.lean` checks it with `checkModelList`. -/
def modelsShard5_c18 : List ModelSpec :=
  modelsShard5_c18_g0 ++ modelsShard5_c18_g1 ++ modelsShard5_c18_g2 ++ modelsShard5_c18_g3 ++ modelsShard5_c18_g4 ++ modelsShard5_c18_g5 ++ modelsShard5_c18_g6 ++ modelsShard5_c18_g7

/-- Group `0` of `modelsShard5_c19`: entries `4136` to `4139` of `enumMode1Models` (`4` models). -/
def modelsShard5_c19_g0 : List ModelSpec := [
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14]⟩,
  ⟨12, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14]⟩,
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13]⟩
]

/-- Group `1` of `modelsShard5_c19`: entries `4140` to `4143` of `enumMode1Models` (`4` models). -/
def modelsShard5_c19_g1 : List ModelSpec := [
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13]⟩,
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13]⟩,
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14]⟩
]

/-- Group `2` of `modelsShard5_c19`: entries `4144` to `4147` of `enumMode1Models` (`4` models). -/
def modelsShard5_c19_g2 : List ModelSpec := [
  ⟨13, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14]⟩,
  ⟨14, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
  ⟨14, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14]⟩,
  ⟨14, 1, 1, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14]⟩
]

/-- Chunk `19` of `modelsShard5`: entries `4136` to `4147` of `enumMode1Models` (`12` models), in the `3` groups `modelsShard5_c19_g0 ++ … ++ modelsShard5_c19_g2`.
The theorem `certsShard5_c19_ok` in `Cert5/Part10.lean` checks it with `checkModelList`. -/
def modelsShard5_c19 : List ModelSpec :=
  modelsShard5_c19_g0 ++ modelsShard5_c19_g1 ++ modelsShard5_c19_g2

/-- Shard `5` of the model list: entries `3634` to `4147` of `enumMode1Models` (`514` models),
in the `20` chunks `modelsShard5_c0 ++ … ++ modelsShard5_c19`; `certsShard5_valid` in
`Cert5.lean` proves `∃ ts, checkModelList modelsShard5 ts = true`. -/
def modelsShard5 : List ModelSpec :=
  modelsShard5_c0 ++ modelsShard5_c1 ++ modelsShard5_c2 ++ modelsShard5_c3 ++ modelsShard5_c4 ++ modelsShard5_c5 ++ modelsShard5_c6 ++ modelsShard5_c7 ++ modelsShard5_c8 ++ modelsShard5_c9 ++ modelsShard5_c10 ++ modelsShard5_c11 ++ modelsShard5_c12 ++ modelsShard5_c13 ++ modelsShard5_c14 ++ modelsShard5_c15 ++ modelsShard5_c16 ++ modelsShard5_c17 ++ modelsShard5_c18 ++ modelsShard5_c19

end ClassicalSchur.TriangleRamseyFour62
