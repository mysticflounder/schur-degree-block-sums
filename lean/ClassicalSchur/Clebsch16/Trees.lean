/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
module

public import ClassicalSchur.Clebsch16.Base

@[expose] public section

/-!
# Kernel-checked classification and extension trees for `K_16` and `K_15`

Contains the finite decision trees `clebsch16Tree` (149 split nodes, 2756 nodes total)
and `k15DeficientTree` (474 split nodes, 6510 nodes total), checked by
`decide +kernel` against `checkKTree` of `ClassicalSchur.Clebsch16.Base`.
-/

namespace ClassicalSchur.Clebsch16

open KTree

private def clebsch16Tree : KTree :=
    (PropStar 1 6 0 (PropStar 1 8 0 (S 6 11 X (PropStar 6 11 1 (PropStar 6 13 2 (PropStar 8 13 1
    (PropStar 8 10 2 (S 1 7 X (PropStar 1 7 1 (S 1 12 X (PropStar 1 12 1 (PropStar 1 3 2
    (PropStar 1 4 2 (S 3 14 (PropStar 3 14 0 (PropStar 3 15 1 (PropStar 3 13 2 (PropStar 4 15 0
    (PropStar 4 14 1 (PropStar 4 11 2 (S 2 11 (PropStar 2 11 0 (PropStar 2 5 2 (PropStar 5 12 0
    (PropStar 5 13 1 (PropStar 5 11 2 (PropStar 5 8 0 (PropStar 5 7 2 (PropStar 2 7 0
    (PropStar 5 9 1 (PropStar 1 9 2 (PropStar 4 9 0 (PropStar 8 15 2 (PropStar 9 13 0
    (PropStar 2 4 2 (PropStar 2 8 1 (PropStar 2 13 0 (PropStar 7 11 1 (PropStar 4 13 2
    (PropStar 9 14 1 (PropStar 9 12 2 (PropStar 2 9 1 (PropStar 3 9 0 (PropStar 7 12 0
    (PropStar 2 5 2 (PropStar 5 14 0 (Dead 14 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 2 11 1 (S 2 14 (PropStar 2 14 0 (PropStar 2 13 2 (PropStar 2 6 0 (PropStar 2 7 2
    (PropStar 2 10 1 (PropStar 1 10 2 (PropStar 3 10 0 (PropStar 10 11 0 (PropStar 3 6 1
    (PropStar 3 11 2 (PropStar 5 7 0 (PropStar 6 14 2 (PropStar 10 14 1 (PropStar 4 10 0
    (PropStar 10 12 2 (PropStar 7 12 0 (PropStar 5 12 2 (PropStar 7 13 1 (PropStar 7 15 0
    (DegOver5 6 2) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 5 2 (PropStar 5 14 0
    (PropStar 5 13 1 (PropStar 2 5 2 (S 6 14 (PropStar 6 14 0 (PropStar 3 6 1 (PropStar 6 15 2
    (PropStar 8 15 0 (PropStar 9 15 1 (PropStar 9 13 0 (PropStar 4 8 1 (PropStar 8 14 2
    (PropStar 10 14 1 (PropStar 10 11 0 (PropStar 9 12 2 (PropStar 7 12 0 (PropStar 8 10 2 (S 1 9 X
    (PropStar 1 9 1 (DegClear 1 1 (PropStar 1 10 2 (PropStar 4 10 0 (PropStar 4 6 2 (PropStar 2 6 0
    (PropStar 2 7 2 (PropStar 4 14 1 (PropStar 5 7 0 (PropStar 5 12 2 (PropStar 3 12 0
    (PropStar 3 5 2 (PropStar 10 15 1 (PropStar 9 10 0 (PropStar 3 9 2 (PropStar 12 13 0
    (PropStar 2 7 2 (PropStar 7 13 1 (Iso false [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2 (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 3 10 1
    (PropStar 10 15 2 (PropStar 5 8 0 (PropStar 5 7 2 (PropStar 2 7 0 (PropStar 2 12 2
    (PropStar 2 6 2 (PropStar 4 6 0 (PropStar 7 15 1 (PropStar 7 10 2 (PropStar 4 14 1
    (PropStar 9 13 0 (PropStar 11 12 0 (PropStar 1 5 1 (PropStar 2 9 1 (PropStar 5 7 2
    (Iso false [0,1,5,4,3,2,8,7,6,10,9,13,12,11,15,14]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 14 2 (PropStar 2 6 0 (PropStar 2 7 2 (PropStar 2 10 1
    (PropStar 1 10 2 (DegUnder 14) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) (PropStar 3 14 1
    (PropStar 4 14 0 (PropStar 4 15 1 (PropStar 4 13 2 (PropStar 3 15 0 (PropStar 3 11 2 (S 2 13
    (PropStar 2 13 0 (PropStar 2 5 2 (PropStar 5 12 0 (PropStar 5 11 1 (PropStar 5 13 2
    (PropStar 5 6 0 (PropStar 5 7 2 (PropStar 2 7 0 (PropStar 5 10 1 (PropStar 1 10 2
    (PropStar 4 10 0 (PropStar 6 14 2 (PropStar 10 11 0 (PropStar 2 4 2 (PropStar 2 6 1
    (PropStar 2 11 0 (PropStar 7 13 1 (PropStar 4 11 2 (PropStar 10 14 1 (PropStar 10 12 2
    (PropStar 3 10 0 (PropStar 7 12 0 (PropStar 10 15 1 (PropStar 2 5 2 (PropStar 5 15 0
    (Dead 14 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 13 1 (S 2 15
    (PropStar 2 15 0 (PropStar 2 11 2 (PropStar 2 8 0 (PropStar 2 7 2 (PropStar 2 9 1
    (PropStar 1 9 2 (PropStar 3 9 0 (PropStar 9 13 0 (PropStar 3 8 1 (PropStar 3 13 2
    (PropStar 5 7 0 (PropStar 8 15 2 (PropStar 9 14 1 (PropStar 9 12 2 (PropStar 7 12 0
    (PropStar 5 12 2 (PropStar 7 11 1 (PropStar 7 14 0 (PropStar 4 7 1 (DegUnder 7) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 5 2 (PropStar 5 15 0 (PropStar 5 11 1 (PropStar 2 5 2
    (S 6 14 (PropStar 6 14 0 (PropStar 4 6 1 (PropStar 6 15 2 (PropStar 8 15 0 (PropStar 9 15 1
    (PropStar 9 13 0 (PropStar 3 8 1 (PropStar 8 14 2 (PropStar 10 14 1 (PropStar 10 11 0
    (PropStar 9 12 2 (PropStar 7 12 0 (PropStar 8 10 2 (S 1 9 X (PropStar 1 9 1 (DegClear 1 1
    (PropStar 1 10 2 (PropStar 3 10 0 (PropStar 3 6 2 (PropStar 5 6 0 (PropStar 5 7 2
    (PropStar 2 7 0 (PropStar 2 12 2 (PropStar 2 8 2 (PropStar 3 14 1 (PropStar 4 8 0
    (PropStar 10 15 1 (PropStar 10 11 0 (PropStar 4 9 2 (PropStar 12 13 0 (PropStar 4 7 1
    (PropStar 5 7 2 (PropStar 7 13 1 (Iso false [0,1,5,4,3,2,6,7,8,9,10,11,12,13,14,15]) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2 (PropStar 4 9 0 (PropStar 4 8 2 (PropStar 2 8 0
    (PropStar 2 7 2 (PropStar 4 10 1 (PropStar 5 7 0 (PropStar 5 12 2 (PropStar 3 12 0
    (PropStar 3 5 2 (PropStar 7 15 1 (PropStar 7 13 2 (PropStar 3 14 1 (PropStar 9 10 0
    (PropStar 11 12 0 (PropStar 1 3 2 (PropStar 1 2 1 (PropStar 2 7 2 (PropStar 5 9 1
    (Iso false [0,1,2,3,4,5,8,7,6,10,9,13,12,11,15,14]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 14 2 (PropStar 5 6 0 (PropStar 5 7 2 (PropStar 2 7 0
    (PropStar 2 8 2 (PropStar 8 15 0 (PropStar 3 8 1 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) )
    ) ) ) ) X ) ) ) ) (PropStar 1 12 2 (S 2 7 (PropStar 2 7 0 (S 2 6 X (PropStar 2 6 1 (S 2 8 X
    (PropStar 2 8 1 (S 3 6 (PropStar 3 6 0 (S 3 10 X (PropStar 3 10 1 (S 4 10 (PropStar 4 10 0
    (S 4 9 X (PropStar 4 9 1 (S 5 9 (PropStar 5 9 0 (S 3 12 (PropStar 3 12 0 (S 3 11 X
    (PropStar 3 11 1 (PropStar 10 11 0 (PropStar 4 11 2 (PropStar 2 11 0 (PropStar 2 5 2
    (PropStar 1 5 1 (PropStar 1 10 2 (PropStar 10 12 1 (PropStar 10 15 2 (PropStar 2 15 1
    (Dead 1 15) ) ) ) ) ) ) ) ) ) ) (PropStar 3 11 2 (PropStar 3 8 0 (PropStar 3 9 2 (PropStar 1 2 1
    (PropStar 3 4 1 (S 9 11 (PropStar 9 11 0 (PropStar 5 11 1 (PropStar 5 10 2 (PropStar 10 11 1
    (PropStar 2 10 0 (PropStar 4 5 1 (PropStar 5 7 0 (PropStar 5 6 2 (PropStar 5 13 0
    (PropStar 5 14 2 (PropStar 10 14 0 (Dead 6 14) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 11 1
    (PropStar 9 13 0 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 3 14 1 (Dead 7 14) ) ) ) ) ) X ) )
    ) ) ) ) ) ) (PropStar 3 12 1 (PropStar 4 12 0 (PropStar 10 12 2 (PropStar 1 5 1 (PropStar 5 10 2
    (PropStar 5 8 1 (PropStar 2 10 0 (PropStar 5 7 0 (S 1 14 X (PropStar 1 14 1 (DegClear 1 1
    (PropStar 1 9 2 (PropStar 1 15 2 (PropStar 3 15 0 (PropStar 9 15 1 (DegOver5 9 0) ) ) ) ) ) )
    (PropStar 1 14 2 (PropStar 3 14 0 (PropStar 3 15 2 (PropStar 1 15 1 (PropStar 5 15 0
    (PropStar 7 15 2 (PropStar 10 15 0 (PropStar 9 15 1 (PropStar 9 13 0 (PropStar 1 9 2 (Dead 9 12)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X (PropStar 5 9 2 (PropStar 5 7 0 (PropStar 5 6 1
    (PropStar 4 6 2 (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 5 8 1 (PropStar 4 8 0 (S 3 11
    (PropStar 3 11 0 (PropStar 3 12 1 (PropStar 4 12 0 (PropStar 4 13 1 (PropStar 9 13 0
    (PropStar 3 15 2 (PropStar 8 15 0 (PropStar 1 15 1 (PropStar 7 15 2 (PropStar 3 7 1 (Dead 4 7) )
    ) ) ) ) ) ) ) ) ) (PropStar 3 11 1 (PropStar 10 11 0 (PropStar 2 4 2 (PropStar 2 11 0
    (PropStar 2 5 2 (DegClear 11 0 (PropStar 5 9 2 (PropStar 9 11 1 (PropStar 9 13 0
    (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 7 14 1 (PropStar 1 14 2 (Dead 3 14) ) ) ) ) ) ) ) )
    ) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 9 2 (PropStar 1 9 1 (PropStar 4 6 1
    (PropStar 2 9 0 (PropStar 2 5 2 (S 4 11 (PropStar 4 11 0 (PropStar 4 12 1 (PropStar 3 12 0
    (PropStar 4 15 2 (PropStar 1 15 1 (PropStar 9 15 0 (Dead 2 15) ) ) ) ) ) ) X (PropStar 4 11 2
    (PropStar 2 11 0 (PropStar 9 11 1 (PropStar 9 13 0 (PropStar 2 13 2 (PropStar 9 14 2
    (PropStar 6 14 0 (PropStar 7 14 1 (PropStar 10 13 1 (PropStar 10 11 0 (PropStar 10 15 2
    (PropStar 2 15 1 (PropStar 1 15 2 (DegUnder 4) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 4 10 2 (PropStar 1 5 1 (PropStar 2 10 0 (S 1 9 X (PropStar 1 9 1 (PropStar 2 9 2
    (PropStar 5 9 0 (PropStar 5 10 2 (PropStar 5 8 1 (PropStar 4 8 0 (PropStar 3 4 1 (PropStar 3 7 2
    (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 5 7 0 (DegClear 1 1 (PropStar 1 3 2 (PropStar 1 4 2
    (DegForce 3 2 (PropStar 3 13 2 (PropStar 5 13 0 (PropStar 7 13 1 (PropStar 9 13 1 (DegClear 13 1
    (S 2 11 (PropStar 2 11 0 (PropStar 10 11 1 (PropStar 3 11 0 (PropStar 3 12 1 (Dead 12 15) ) ) )
    ) X (PropStar 2 11 2 (DegUnder 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2
    (S 9 13 (PropStar 9 13 0 (PropStar 9 12 1 (PropStar 9 14 2 (PropStar 1 14 1 (PropStar 7 14 0
    (Dead 6 14) ) ) ) ) ) (PropStar 9 13 1 (S 9 15 (PropStar 9 15 0 (PropStar 8 15 2
    (PropStar 10 15 1 (PropStar 1 15 2 (PropStar 3 15 0 (PropStar 3 9 1 (PropStar 2 9 2
    (PropStar 2 11 0 (PropStar 4 9 0 (PropStar 4 15 1 (PropStar 4 12 0 (PropStar 4 13 2
    (PropStar 2 13 0 (Dead 10 13) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 9 15 2 (PropStar 1 15 1
    (PropStar 7 15 0 (PropStar 2 15 2 (PropStar 5 15 0 (PropStar 5 7 2 (PropStar 5 10 0
    (PropStar 5 9 1 (PropStar 8 10 2 (Dead 10 15) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) )
    (PropStar 3 10 2 (PropStar 1 10 1 (PropStar 5 10 0 (PropStar 3 4 1 (PropStar 3 8 0 (S 1 9 X
    (PropStar 1 9 1 (PropStar 5 9 2 (PropStar 5 6 1 (PropStar 2 9 0 (PropStar 2 4 2 (PropStar 3 4 1
    (PropStar 5 7 0 (DegClear 1 1 (PropStar 1 3 2 (PropStar 1 4 2 (DegForce 3 2 (PropStar 3 5 2
    (PropStar 5 11 0 (PropStar 10 11 1 (PropStar 3 10 2 (PropStar 10 13 0 (PropStar 5 13 1
    (PropStar 5 15 2 (PropStar 8 15 0 (PropStar 3 15 1 (Dead 9 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) (PropStar 1 9 2 (PropStar 3 9 1 (PropStar 4 9 0 (S 9 12 (PropStar 9 12 0 (PropStar 4 12 1
    (PropStar 3 12 0 (PropStar 9 13 1 (PropStar 3 13 2 (PropStar 7 9 2 (DegForce 9 1 (PropStar 5 9 1
    (PropStar 5 13 0 (PropStar 2 5 2 (PropStar 10 13 1 (PropStar 10 11 0 (PropStar 10 15 2
    (PropStar 8 15 0 (PropStar 7 15 1 (Dead 3 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 12 1
    (PropStar 3 12 0 (S 1 14 X (PropStar 1 14 1 (DegClear 1 1 (PropStar 1 15 2 (PropStar 9 15 0
    (PropStar 4 15 1 (PropStar 3 15 0 (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 2 13 0
    (PropStar 2 14 2 (PropStar 2 9 0 (PropStar 5 14 0 (PropStar 10 14 2 (Dead 2 14) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 14 2 (PropStar 9 14 0 (PropStar 4 14 1 (PropStar 9 15 2 (PropStar 1 15 1
    (PropStar 7 15 0 (PropStar 2 15 2 (PropStar 5 15 0 (PropStar 10 15 2 (Dead 8 15) ) ) ) ) ) ) ) )
    ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 6 2 (PropStar 3 8 0 (PropStar 3 9 1 (S 3 13
    (PropStar 3 13 0 (PropStar 3 12 1 (PropStar 3 14 2 (PropStar 1 14 1 (PropStar 6 14 0
    (PropStar 7 14 2 (PropStar 10 14 1 (PropStar 1 10 2 (PropStar 10 12 0 (Dead 11 12) ) ) ) ) ) ) )
    ) ) (PropStar 3 13 1 (PropStar 9 13 0 (S 9 14 X (PropStar 9 14 1 (PropStar 9 12 2
    (PropStar 1 9 1 (PropStar 1 14 2 (PropStar 3 14 0 (PropStar 3 15 2 (PropStar 1 15 1 (DegUnder 9)
    ) ) ) ) ) ) ) (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 7 14 1 (PropStar 1 14 2
    (PropStar 1 5 1 (S 1 10 X (PropStar 1 10 1 (DegClear 1 1 (PropStar 1 15 2 (PropStar 3 15 0
    (PropStar 3 14 1 (PropStar 3 7 2 (PropStar 7 11 0 (PropStar 4 14 0 (PropStar 2 4 2
    (PropStar 2 13 0 (PropStar 2 9 2 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 10 2
    (PropStar 10 14 1 (PropStar 10 11 0 (Dead 11 12) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) )
    (PropStar 2 8 2 (PropStar 2 11 0 (S 5 8 (PropStar 5 8 0 (PropStar 5 7 2 (PropStar 5 9 1
    (PropStar 1 9 2 (PropStar 4 9 0 (PropStar 4 8 1 (DegForce 8 1 (PropStar 8 12 1 (Dead 12 14) ) )
    ) ) ) ) ) ) (PropStar 5 8 1 (PropStar 4 8 0 (S 1 15 X (PropStar 1 15 1 (PropStar 2 15 2
    (PropStar 8 15 0 (PropStar 4 15 1 (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 5 15 0
    (PropStar 7 15 2 (PropStar 9 15 1 (PropStar 1 9 2 (Dead 4 9) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 15 2 (S 8 15 (PropStar 8 15 0 (PropStar 4 15 1 (PropStar 3 15 0 (PropStar 4 12 0
    (PropStar 4 13 2 (S 3 14 X (PropStar 3 14 1 (PropStar 3 11 2 (PropStar 3 8 1 (PropStar 8 14 2
    (PropStar 6 14 0 (PropStar 10 14 1 (PropStar 10 11 0 (PropStar 10 12 2 (PropStar 1 10 1
    (Dead 2 10) ) ) ) ) ) ) ) ) ) (PropStar 3 14 2 (PropStar 1 14 1 (PropStar 5 14 0
    (PropStar 5 13 2 (PropStar 2 5 2 (PropStar 2 15 1 (PropStar 2 12 2 (PropStar 2 13 0
    (PropStar 2 14 2 (PropStar 8 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 8 15 2 (PropStar 2 15 1 (PropStar 6 15 0 (PropStar 3 6 2 (PropStar 10 15 1
    (PropStar 2 10 0 (PropStar 2 12 2 (PropStar 3 15 0 (PropStar 3 14 1 (PropStar 6 14 2
    (PropStar 3 5 2 (PropStar 3 12 0 (PropStar 3 13 1 (PropStar 3 8 0 (PropStar 3 9 1 (DegUnder 2) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) (PropStar 2 6 2 (PropStar 2 8 1
    (PropStar 2 13 0 (S 5 6 (PropStar 5 6 0 (PropStar 5 7 2 (PropStar 5 10 1 (PropStar 1 10 2
    (PropStar 4 10 0 (PropStar 4 6 1 (DegForce 6 1 (PropStar 6 12 1 (Dead 12 15) ) ) ) ) ) ) ) )
    (PropStar 5 6 1 (PropStar 4 6 0 (S 1 14 X (PropStar 1 14 1 (PropStar 2 14 2 (PropStar 6 14 0
    (PropStar 4 14 1 (PropStar 4 12 0 (PropStar 4 11 2 (PropStar 5 14 0 (PropStar 7 14 2
    (PropStar 10 14 1 (PropStar 1 10 2 (Dead 4 10) ) ) ) ) ) ) ) ) ) ) (PropStar 1 14 2 (S 6 14
    (PropStar 6 14 0 (PropStar 4 14 1 (PropStar 3 14 0 (PropStar 4 12 0 (PropStar 4 11 2 (S 3 15 X
    (PropStar 3 15 1 (PropStar 3 13 2 (PropStar 3 6 1 (PropStar 6 15 2 (PropStar 8 15 0
    (PropStar 9 15 1 (PropStar 9 13 0 (PropStar 9 12 2 (PropStar 1 9 1 (Dead 2 9) ) ) ) ) ) ) ) ) )
    (PropStar 3 15 2 (PropStar 1 15 1 (PropStar 5 15 0 (PropStar 5 11 2 (PropStar 2 5 2
    (PropStar 2 14 1 (PropStar 2 11 0 (PropStar 2 6 2 (PropStar 6 12 1 (Dead 12 15) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) X (PropStar 6 14 2 (PropStar 2 14 1 (PropStar 8 14 0 (PropStar 3 8 2
    (PropStar 9 14 1 (PropStar 2 9 0 (PropStar 2 12 2 (PropStar 3 14 0 (PropStar 3 15 1
    (PropStar 8 15 2 (PropStar 3 5 2 (PropStar 3 12 0 (PropStar 3 11 1 (PropStar 3 6 0
    (PropStar 3 10 1 (DegUnder 2) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) X
    (PropStar 2 7 2 (PropStar 5 7 0 (S 2 9 (PropStar 2 9 0 (PropStar 2 10 1 (PropStar 1 10 2
    (PropStar 3 10 0 (S 5 6 X (PropStar 5 6 1 (S 4 7 (PropStar 4 7 0 (PropStar 4 6 2 (PropStar 4 8 1
    (PropStar 5 8 2 (PropStar 4 13 0 (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 10 12 1
    (PropStar 4 14 2 (PropStar 1 14 1 (PropStar 2 14 0 (PropStar 5 11 0 (PropStar 5 12 2 (Dead 8 12)
    ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 4 1 (S 4 12 (PropStar 4 12 0 (S 4 6 (PropStar 4 6 0
    (PropStar 4 5 1 (S 10 11 (PropStar 10 11 0 (PropStar 10 12 1 (PropStar 10 15 2 (PropStar 1 15 1
    (PropStar 7 15 0 (Dead 8 15) ) ) ) ) ) (PropStar 10 11 1 (PropStar 4 11 2 (PropStar 2 11 0
    (S 10 14 (PropStar 10 14 0 (PropStar 6 14 2 (PropStar 9 14 1 (PropStar 9 11 2 (PropStar 7 10 2
    (S 1 9 X (PropStar 1 9 1 (PropStar 1 14 2 (PropStar 3 14 1 (PropStar 3 9 2 (PropStar 3 12 0
    (Dead 11 12) ) ) ) ) ) (PropStar 1 9 2 (PropStar 9 12 0 (PropStar 4 9 1 (Dead 3 9) ) ) ) ) ) ) )
    ) ) X (PropStar 10 14 2 (PropStar 1 14 1 (PropStar 7 14 0 (PropStar 5 14 2 (PropStar 2 14 0
    (PropStar 5 10 0 (PropStar 6 9 2 (PropStar 9 14 1 (PropStar 1 9 2 (PropStar 9 12 0
    (PropStar 4 9 1 (Dead 3 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) X (PropStar 4 6 2
    (PropStar 4 13 1 (PropStar 4 8 0 (PropStar 4 9 1 (PropStar 3 9 2 (PropStar 9 13 0
    (PropStar 3 6 1 (PropStar 5 13 2 (PropStar 2 13 1 (PropStar 3 13 0 (PropStar 3 12 1
    (PropStar 3 14 2 (PropStar 1 14 1 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 12 1
    (PropStar 3 12 0 (PropStar 10 12 1 (PropStar 4 10 0 (PropStar 4 6 2 (PropStar 4 9 1
    (PropStar 3 9 2 (PropStar 3 6 1 (PropStar 3 11 2 (PropStar 5 11 0 (PropStar 9 11 1
    (PropStar 9 13 0 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 3 7 0 (PropStar 3 8 1
    (PropStar 7 12 2 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X ) ) (PropStar 5 6 2
    (PropStar 3 6 1 (PropStar 5 8 1 (PropStar 5 13 0 (DegForce 6 1 (PropStar 6 12 1 (Dead 12 15) ) )
    ) ) ) ) ) ) ) ) ) (PropStar 2 9 1 (PropStar 1 9 2 (PropStar 3 9 0 (S 2 10 (PropStar 2 10 0
    (S 5 8 X (PropStar 5 8 1 (S 4 7 (PropStar 4 7 0 (PropStar 4 8 2 (PropStar 4 6 1 (PropStar 5 6 2
    (PropStar 4 11 0 (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 9 12 1 (PropStar 4 15 2
    (PropStar 1 15 1 (PropStar 2 15 0 (PropStar 5 13 0 (PropStar 5 12 2 (Dead 6 12) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 3 4 1 (S 4 12 (PropStar 4 12 0 (S 4 8 (PropStar 4 8 0 (PropStar 4 5 1
    (S 9 13 (PropStar 9 13 0 (PropStar 9 12 1 (PropStar 9 14 2 (PropStar 1 14 1 (PropStar 7 14 0
    (Dead 6 14) ) ) ) ) ) (PropStar 9 13 1 (PropStar 4 13 2 (PropStar 2 13 0 (S 9 15
    (PropStar 9 15 0 (PropStar 8 15 2 (PropStar 10 15 1 (PropStar 10 13 2 (PropStar 7 9 2 (S 1 10 X
    (PropStar 1 10 1 (PropStar 1 15 2 (PropStar 3 15 1 (PropStar 3 10 2 (PropStar 3 12 0
    (Dead 12 13) ) ) ) ) ) (PropStar 1 10 2 (PropStar 10 12 0 (PropStar 4 10 1 (Dead 3 10) ) ) ) ) )
    ) ) ) ) X (PropStar 9 15 2 (PropStar 1 15 1 (PropStar 7 15 0 (PropStar 5 15 2 (PropStar 2 15 0
    (PropStar 5 9 0 (PropStar 6 15 1 (PropStar 8 10 2 (PropStar 10 15 1 (PropStar 1 10 2
    (PropStar 10 12 0 (PropStar 4 10 1 (Dead 3 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) X
    (PropStar 4 8 2 (PropStar 4 11 1 (PropStar 4 6 0 (PropStar 4 10 1 (PropStar 3 10 2
    (PropStar 10 11 0 (PropStar 3 8 1 (PropStar 5 11 2 (PropStar 2 11 1 (PropStar 3 11 0
    (PropStar 3 12 1 (PropStar 3 15 2 (PropStar 1 15 1 (Dead 10 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 9 12 1 (PropStar 4 9 0 (PropStar 4 8 2
    (PropStar 4 10 1 (PropStar 3 10 2 (PropStar 3 7 0 (PropStar 3 8 1 (PropStar 3 13 2
    (PropStar 5 13 0 (PropStar 3 6 1 (PropStar 10 13 1 (PropStar 10 11 0 (PropStar 7 10 2
    (Dead 10 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X ) ) (PropStar 5 8 2 (PropStar 3 8 1
    (PropStar 5 6 1 (PropStar 5 11 0 (DegForce 8 1 (PropStar 8 12 1 (Dead 12 14) ) ) ) ) ) ) ) )
    (PropStar 2 10 1 (PropStar 3 10 2 (Dead 1 10) ) ) X ) ) ) ) X ) ) ) ) ) ) ) (PropStar 1 7 2
    (PropStar 1 2 1 (PropStar 1 5 1 (S 2 9 (PropStar 2 9 0 (PropStar 2 10 2 (PropStar 2 8 1
    (PropStar 5 10 0 (PropStar 5 9 2 (PropStar 5 6 1 (S 9 13 (PropStar 9 13 0 (PropStar 2 13 2
    (PropStar 10 13 1 (PropStar 10 11 0 (PropStar 5 11 2 (PropStar 10 15 2 (PropStar 8 15 0
    (PropStar 7 15 1 (PropStar 9 11 1 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 7 14 1
    (DegForce 11 2 (PropStar 4 11 2 (DegForce 13 2 (PropStar 3 13 2 (DegClear 7 2 (PropStar 7 12 0
    (S 3 9 (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 3 4 1 (PropStar 4 10 0 (PropStar 4 6 2 (S 2 6
    (PropStar 2 6 0 (PropStar 2 7 1 (PropStar 2 14 2 (PropStar 10 14 1 (PropStar 3 7 0
    (PropStar 10 12 2 (PropStar 8 12 1 (PropStar 1 3 2 (PropStar 2 12 0 (PropStar 2 3 1
    (PropStar 3 11 0 (S 1 12 X (PropStar 1 12 1 (PropStar 1 15 2 (PropStar 3 15 1 (PropStar 4 15 0
    (PropStar 4 8 1 (PropStar 4 14 1 (PropStar 5 8 0 (PropStar 6 9 2 (PropStar 3 5 2
    (PropStar 12 13 0 (PropStar 5 7 1 (Iso true [0,1,10,8,15,12,11,7,13,2,3,9,6,14,4,5]) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 3 15 2 (PropStar 1 15 1 (PropStar 4 12 0
    (PropStar 4 7 1 (PropStar 4 13 1 (PropStar 5 7 0 (PropStar 6 9 2 (PropStar 14 15 0
    (PropStar 5 8 1 (Iso false [0,3,4,5,1,2,10,9,8,7,6,14,13,12,11,15]) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) (PropStar 2 6 1 (PropStar 2 11 0 (PropStar 2 15 1 (PropStar 2 12 2
    (PropStar 10 12 1 (PropStar 1 3 2 (PropStar 3 6 0 (PropStar 3 7 1 (PropStar 3 14 2
    (PropStar 1 14 1 (PropStar 4 7 0 (PropStar 4 12 1 (PropStar 4 8 1 (PropStar 5 8 0
    (PropStar 6 9 2 (PropStar 13 14 0 (PropStar 1 4 2 (PropStar 2 4 2 (PropStar 3 12 0
    (PropStar 5 7 1 (Iso false [0,3,2,1,5,4,8,9,10,6,7,12,13,14,15,11]) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 3 9 1 (PropStar 3 11 0 (DegForce 9 0 (PropStar 4 9 0
    (DegUnder 10) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 13 1 (S 9 15
    (PropStar 9 15 0 (PropStar 8 15 2 (PropStar 10 15 1 (PropStar 1 15 2 (PropStar 9 11 2
    (PropStar 5 11 0 (PropStar 10 11 1 (DegForce 15 2 (PropStar 5 15 2 (Dead 2 15) ) ) ) ) ) ) ) ) )
    X (PropStar 9 15 2 (S 5 15 (PropStar 5 15 0 (PropStar 5 11 2 (PropStar 9 11 0 (PropStar 2 11 1
    (PropStar 3 11 0 (PropStar 3 9 1 (PropStar 10 11 1 (DegClear 11 0 (DegClear 11 1
    (PropStar 4 11 2 (S 1 12 X (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 9 12 2 (PropStar 1 15 2
    (PropStar 3 15 1 (PropStar 5 12 0 (PropStar 10 12 2 (PropStar 2 12 0 (PropStar 2 13 2
    (PropStar 2 6 0 (PropStar 5 13 1 (PropStar 4 13 0 (PropStar 4 14 1 (PropStar 5 8 0
    (PropStar 5 7 1 (PropStar 4 7 0 (PropStar 5 14 2 (PropStar 2 14 0 (PropStar 7 15 1
    (PropStar 3 7 0 (PropStar 6 8 2 (PropStar 13 14 0 (PropStar 2 10 2 (PropStar 3 15 1
    (PropStar 4 6 2 (PropStar 4 8 1 (Iso false [0,4,3,2,1,5,10,6,7,8,9,15,14,13,12,11]) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 9 12 2
    (PropStar 1 3 2 (PropStar 1 15 1 (PropStar 10 15 2 (PropStar 8 15 0 (PropStar 5 8 1
    (PropStar 4 8 0 (DegOver5 9 2) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 5 15 1
    (PropStar 6 15 0 (PropStar 7 15 1 (PropStar 1 15 2 (PropStar 4 15 0 (PropStar 4 6 2
    (PropStar 4 14 1 (PropStar 6 14 2 (PropStar 2 4 2 (PropStar 5 7 0 (DegForce 4 2 (PropStar 4 12 2
    (PropStar 1 12 1 (PropStar 2 12 0 (PropStar 2 11 1 (PropStar 2 6 0 (PropStar 2 7 1
    (PropStar 1 14 2 (PropStar 3 7 0 (PropStar 3 8 2 (PropStar 3 11 0 (PropStar 2 10 2
    (DegOver5 15 1) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) X ) ) ) ) ) ) ) X
    (PropStar 2 9 2 (PropStar 5 9 0 (PropStar 5 10 2 (PropStar 5 8 1 (PropStar 2 10 0
    (PropStar 2 6 1 (S 9 13 (PropStar 9 13 0 (PropStar 5 13 2 (PropStar 10 13 1 (PropStar 10 11 0
    (PropStar 2 11 2 (PropStar 10 15 2 (PropStar 8 15 0 (PropStar 7 15 1 (PropStar 9 11 1
    (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 7 14 1 (DegForce 11 2 (PropStar 3 11 2
    (DegForce 13 2 (PropStar 4 13 2 (DegClear 7 2 (PropStar 7 12 0 (S 3 10 (PropStar 3 10 0
    (PropStar 3 6 2 (PropStar 3 4 1 (PropStar 4 9 0 (PropStar 4 8 2 (S 2 7 (PropStar 2 7 0
    (PropStar 2 8 1 (PropStar 3 8 0 (PropStar 3 7 1 (PropStar 3 15 2 (PropStar 1 15 1
    (PropStar 1 12 2 (PropStar 4 7 0 (PropStar 4 12 1 (PropStar 4 6 1 (PropStar 5 6 0
    (PropStar 6 12 2 (PropStar 8 12 1 (PropStar 8 14 2 (PropStar 11 15 0 (PropStar 1 10 1
    (PropStar 1 3 2 (PropStar 13 14 0 (PropStar 2 4 2 (PropStar 2 5 2 (PropStar 5 7 1
    (Iso false [0,3,2,1,5,4,10,9,8,7,6,14,13,12,11,15]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 2 7 1 (PropStar 2 14 0 (PropStar 2 13 1 (PropStar 2 15 2 (PropStar 9 15 1
    (PropStar 3 7 0 (PropStar 9 12 2 (PropStar 6 12 1 (PropStar 1 3 2 (PropStar 3 13 0 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 3 14 1 (PropStar 4 14 0 (PropStar 4 6 1
    (PropStar 4 15 1 (PropStar 5 6 0 (PropStar 8 10 2 (PropStar 3 5 2 (PropStar 11 12 0
    (PropStar 5 7 1 (Iso true [0,1,10,8,15,12,13,7,11,3,2,14,6,9,5,4]) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 3 14 2 (PropStar 1 14 1 (PropStar 4 12 0
    (PropStar 4 7 1 (PropStar 4 11 1 (PropStar 5 7 0 (PropStar 8 10 2 (PropStar 14 15 0
    (PropStar 5 6 1 (Iso false [0,3,4,5,1,2,8,9,10,6,7,12,13,14,15,11]) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 3 10 1 (PropStar 3 13 0 (DegForce 9 0 (PropStar 4 9 0
    (DegUnder 10) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 13 1 (S 9 15
    (PropStar 9 15 0 (PropStar 8 15 2 (PropStar 10 15 1 (PropStar 1 15 2 (PropStar 9 11 2
    (PropStar 2 11 0 (PropStar 10 11 1 (DegForce 15 2 (PropStar 2 15 2 (Dead 5 15) ) ) ) ) ) ) ) ) )
    X (PropStar 9 15 2 (S 2 15 (PropStar 2 15 0 (PropStar 2 11 2 (PropStar 9 11 0 (PropStar 5 11 1
    (PropStar 4 11 0 (PropStar 4 9 1 (PropStar 10 11 1 (DegClear 11 0 (DegClear 11 1
    (PropStar 3 11 2 (S 1 12 X (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 9 12 2 (PropStar 1 15 2
    (PropStar 4 15 1 (PropStar 2 12 0 (PropStar 10 12 2 (PropStar 3 15 0 (PropStar 3 14 1
    (PropStar 2 14 2 (PropStar 5 14 0 (PropStar 5 13 2 (PropStar 5 6 0 (PropStar 2 13 1
    (PropStar 2 8 0 (PropStar 2 7 1 (PropStar 3 7 0 (PropStar 3 13 0 (PropStar 7 15 1
    (PropStar 4 7 0 (PropStar 6 8 2 (PropStar 13 14 0 (PropStar 3 4 1 (PropStar 3 6 2
    (PropStar 3 8 1 (PropStar 4 6 1 (PropStar 5 10 2
    (Iso false [0,4,3,2,1,5,7,6,10,9,8,13,14,15,11,12]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 12 2 (PropStar 4 12 1 (PropStar 9 12 2 (PropStar 1 4 2 (PropStar 1 15 1
    (PropStar 10 15 2 (PropStar 8 15 0 (PropStar 2 8 1 (PropStar 3 8 0 (DegOver5 9 2) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 15 1 (PropStar 6 15 0 (PropStar 7 15 1 (PropStar 1 15 2
    (PropStar 3 15 0 (PropStar 3 6 2 (PropStar 3 14 1 (PropStar 6 14 2 (PropStar 2 7 0
    (PropStar 3 5 2 (DegForce 2 1 (PropStar 2 3 1 (PropStar 3 8 0 (PropStar 3 9 1 (PropStar 9 14 0
    (PropStar 4 14 2 (PropStar 1 14 1 (PropStar 10 14 2 (Dead 5 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) X ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 6 11 2 (PropStar 8 11 1
    (PropStar 8 13 2 (PropStar 6 13 1 (S 1 7 X (PropStar 1 7 1 (S 1 12 X (PropStar 1 12 1
    (PropStar 1 3 2 (PropStar 1 4 2 (S 3 14 (PropStar 3 14 0 (PropStar 3 15 1 (PropStar 3 13 2
    (PropStar 4 15 0 (PropStar 4 14 1 (PropStar 4 11 2 (S 2 11 (PropStar 2 11 0 (PropStar 2 5 2
    (PropStar 5 12 0 (PropStar 5 13 1 (PropStar 5 11 2 (PropStar 5 6 0 (PropStar 5 7 2
    (PropStar 2 7 0 (PropStar 5 10 1 (PropStar 1 10 2 (PropStar 4 10 0 (PropStar 6 15 2
    (PropStar 10 13 0 (PropStar 2 4 2 (PropStar 2 6 1 (PropStar 2 13 0 (PropStar 7 11 1
    (PropStar 4 13 2 (PropStar 10 14 1 (PropStar 10 12 2 (PropStar 2 10 1 (PropStar 3 10 0
    (PropStar 7 12 0 (PropStar 2 5 2 (PropStar 5 14 0 (Dead 14 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) (PropStar 2 11 1 (S 2 14 (PropStar 2 14 0 (PropStar 2 13 2 (PropStar 2 8 0
    (PropStar 2 7 2 (PropStar 2 9 1 (PropStar 1 9 2 (PropStar 3 9 0 (PropStar 9 11 0 (PropStar 3 8 1
    (PropStar 3 11 2 (PropStar 5 7 0 (PropStar 8 14 2 (PropStar 9 14 1 (PropStar 4 9 0
    (PropStar 9 12 2 (PropStar 7 12 0 (PropStar 5 12 2 (PropStar 7 13 1 (PropStar 7 15 0
    (DegOver5 8 2) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 5 2 (PropStar 5 14 0
    (PropStar 5 13 1 (PropStar 2 5 2 (S 6 15 (PropStar 6 15 0 (PropStar 4 6 1 (PropStar 6 14 2
    (PropStar 8 14 0 (PropStar 9 14 1 (PropStar 9 11 0 (PropStar 3 8 1 (PropStar 8 15 2
    (PropStar 10 15 1 (PropStar 10 13 0 (PropStar 9 12 2 (PropStar 7 12 0 (PropStar 8 10 2 (S 1 9 X
    (PropStar 1 9 1 (DegClear 1 1 (PropStar 1 10 2 (PropStar 3 10 0 (PropStar 3 6 2 (PropStar 5 6 0
    (PropStar 5 7 2 (PropStar 2 7 0 (PropStar 2 12 2 (PropStar 2 8 2 (PropStar 3 15 1
    (PropStar 4 8 0 (PropStar 10 14 1 (PropStar 10 13 0 (PropStar 4 9 2 (PropStar 11 12 0
    (PropStar 4 7 1 (PropStar 5 7 2 (PropStar 7 11 1
    (Iso false [0,1,5,4,3,2,6,7,8,9,10,13,12,11,15,14]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 9 2 (PropStar 4 9 0 (PropStar 4 8 2 (PropStar 2 8 0 (PropStar 2 7 2 (PropStar 4 10 1
    (PropStar 5 7 0 (PropStar 5 12 2 (PropStar 3 12 0 (PropStar 3 5 2 (PropStar 7 14 1
    (PropStar 7 11 2 (PropStar 3 15 1 (PropStar 9 10 0 (PropStar 12 13 0 (PropStar 1 3 2
    (PropStar 1 2 1 (PropStar 2 7 2 (PropStar 5 9 1
    (Iso false [0,1,2,3,4,5,8,7,6,10,9,11,12,13,14,15]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 15 2 (PropStar 5 6 0 (PropStar 5 7 2 (PropStar 2 7 0
    (PropStar 2 8 2 (PropStar 8 14 0 (PropStar 3 8 1 (Dead 8 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) )
    ) ) ) ) (PropStar 3 14 1 (PropStar 4 14 0 (PropStar 4 15 1 (PropStar 4 13 2 (PropStar 3 15 0
    (PropStar 3 11 2 (S 2 13 (PropStar 2 13 0 (PropStar 2 5 2 (PropStar 5 12 0 (PropStar 5 11 1
    (PropStar 5 13 2 (PropStar 5 8 0 (PropStar 5 7 2 (PropStar 2 7 0 (PropStar 5 9 1 (PropStar 1 9 2
    (PropStar 4 9 0 (PropStar 8 14 2 (PropStar 9 11 0 (PropStar 2 4 2 (PropStar 2 8 1
    (PropStar 2 11 0 (PropStar 7 13 1 (PropStar 4 11 2 (PropStar 9 14 1 (PropStar 9 12 2
    (PropStar 3 9 0 (PropStar 7 12 0 (PropStar 9 15 1 (PropStar 2 5 2 (PropStar 5 15 0 (Dead 14 15)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 13 1 (S 2 15 (PropStar 2 15 0
    (PropStar 2 11 2 (PropStar 2 6 0 (PropStar 2 7 2 (PropStar 2 10 1 (PropStar 1 10 2
    (PropStar 3 10 0 (PropStar 10 13 0 (PropStar 3 6 1 (PropStar 3 13 2 (PropStar 5 7 0
    (PropStar 6 15 2 (PropStar 10 14 1 (PropStar 10 12 2 (PropStar 7 12 0 (PropStar 5 12 2
    (PropStar 7 11 1 (PropStar 7 14 0 (PropStar 4 7 1 (DegUnder 7) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) X (PropStar 2 5 2 (PropStar 5 15 0 (PropStar 5 11 1 (PropStar 2 5 2 (S 6 15 (PropStar 6 15 0
    (PropStar 3 6 1 (PropStar 6 14 2 (PropStar 8 14 0 (PropStar 9 14 1 (PropStar 9 11 0
    (PropStar 4 8 1 (PropStar 8 15 2 (PropStar 10 15 1 (PropStar 10 13 0 (PropStar 9 12 2
    (PropStar 7 12 0 (PropStar 8 10 2 (S 1 9 X (PropStar 1 9 1 (DegClear 1 1 (PropStar 1 10 2
    (PropStar 4 10 0 (PropStar 4 6 2 (PropStar 2 6 0 (PropStar 2 7 2 (PropStar 4 15 1
    (PropStar 5 7 0 (PropStar 5 12 2 (PropStar 3 12 0 (PropStar 3 5 2 (PropStar 10 14 1
    (PropStar 9 10 0 (PropStar 3 9 2 (PropStar 11 12 0 (PropStar 2 7 2 (PropStar 7 11 1
    (Iso false [0,1,2,3,4,5,6,7,8,9,10,13,12,11,15,14]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 9 2 (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 3 10 1 (PropStar 10 14 2
    (PropStar 5 8 0 (PropStar 5 7 2 (PropStar 2 7 0 (PropStar 2 12 2 (PropStar 2 6 2 (PropStar 4 6 0
    (PropStar 7 14 1 (PropStar 7 10 2 (PropStar 4 15 1 (PropStar 9 11 0 (PropStar 12 13 0
    (PropStar 1 5 1 (PropStar 2 9 1 (PropStar 5 7 2
    (Iso false [0,1,5,4,3,2,8,7,6,10,9,11,12,13,14,15]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 15 2 (PropStar 2 6 0 (PropStar 2 7 2 (PropStar 2 10 1
    (PropStar 1 10 2 (DegUnder 15) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) X ) ) ) )
    (PropStar 1 12 2 (S 2 7 (PropStar 2 7 0 (S 2 6 X (PropStar 2 6 1 (S 2 8 X (PropStar 2 8 1 (S 3 6
    (PropStar 3 6 0 (S 3 10 X (PropStar 3 10 1 (S 4 10 (PropStar 4 10 0 (S 4 9 X (PropStar 4 9 1
    (S 5 9 (PropStar 5 9 0 (S 3 12 (PropStar 3 12 0 (S 3 13 X (PropStar 3 13 1 (PropStar 10 13 0
    (PropStar 4 13 2 (PropStar 2 13 0 (PropStar 2 5 2 (PropStar 1 5 1 (PropStar 1 10 2
    (PropStar 10 12 1 (PropStar 10 14 2 (PropStar 2 14 1 (Dead 1 14) ) ) ) ) ) ) ) ) ) )
    (PropStar 3 13 2 (PropStar 3 8 0 (PropStar 3 9 2 (PropStar 1 2 1 (PropStar 3 4 1 (S 9 13
    (PropStar 9 13 0 (PropStar 5 13 1 (PropStar 5 10 2 (PropStar 10 13 1 (PropStar 2 10 0
    (PropStar 4 5 1 (PropStar 5 7 0 (PropStar 5 6 2 (PropStar 5 11 0 (PropStar 5 15 2
    (PropStar 10 15 0 (Dead 6 15) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 13 1 (PropStar 9 11 0
    (PropStar 9 15 2 (PropStar 6 15 0 (PropStar 3 15 1 (Dead 7 15) ) ) ) ) ) X ) ) ) ) ) ) ) )
    (PropStar 3 12 1 (PropStar 4 12 0 (PropStar 10 12 2 (PropStar 1 5 1 (PropStar 5 10 2
    (PropStar 5 8 1 (PropStar 2 10 0 (PropStar 5 7 0 (S 1 14 X (PropStar 1 14 1 (DegClear 1 1
    (PropStar 1 9 2 (PropStar 1 15 2 (PropStar 3 15 0 (PropStar 9 15 1 (PropStar 9 12 0
    (PropStar 5 12 1 (Dead 8 12) ) ) ) ) ) ) ) ) (PropStar 1 14 2 (PropStar 3 14 0 (PropStar 3 15 2
    (PropStar 1 15 1 (PropStar 5 15 0 (PropStar 5 11 2 (PropStar 2 11 0 (PropStar 7 15 2
    (PropStar 9 15 1 (PropStar 1 9 2 (PropStar 9 12 0 (PropStar 5 12 1 (Dead 8 12) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X (PropStar 5 9 2 (PropStar 5 7 0 (PropStar 5 6 1 (PropStar 4 6 2
    (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 5 8 1 (PropStar 4 8 0 (S 3 12 (PropStar 3 12 0
    (PropStar 3 13 1 (PropStar 10 13 0 (PropStar 2 4 2 (PropStar 2 13 0 (PropStar 2 5 2
    (PropStar 3 5 2 (PropStar 5 11 0 (DegClear 13 0 (PropStar 5 9 2 (PropStar 9 13 1
    (PropStar 9 11 0 (PropStar 9 15 2 (PropStar 5 15 1 (PropStar 6 15 0 (PropStar 1 15 2 (Dead 3 15)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 12 1 (PropStar 4 12 0 (PropStar 4 11 1
    (PropStar 9 11 0 (PropStar 10 12 2 (PropStar 8 12 1 (PropStar 1 5 1 (PropStar 2 4 2
    (PropStar 2 13 0 (PropStar 2 12 2 (PropStar 5 12 0 (PropStar 5 11 2 (Dead 3 11) ) ) ) ) ) ) ) )
    ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 9 2 (PropStar 1 9 1 (PropStar 4 6 1 (PropStar 2 9 0
    (PropStar 2 5 2 (S 4 13 (PropStar 4 13 0 (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 4 14 2
    (PropStar 1 14 1 (PropStar 9 14 0 (Dead 2 14) ) ) ) ) ) ) X (PropStar 4 13 2 (PropStar 2 13 0
    (PropStar 9 13 1 (PropStar 9 11 0 (PropStar 2 11 2 (PropStar 9 15 2 (PropStar 6 15 0
    (PropStar 7 15 1 (PropStar 10 11 1 (PropStar 10 13 0 (PropStar 10 14 2 (PropStar 2 14 1
    (PropStar 1 14 2 (DegUnder 4) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 10 2
    (PropStar 1 5 1 (PropStar 2 10 0 (S 1 9 X (PropStar 1 9 1 (PropStar 2 9 2 (PropStar 5 9 0
    (PropStar 5 10 2 (PropStar 5 8 1 (PropStar 4 8 0 (PropStar 3 4 1 (PropStar 3 7 2 (PropStar 3 9 0
    (PropStar 3 8 2 (PropStar 5 7 0 (DegClear 1 1 (PropStar 1 3 2 (PropStar 1 4 2 (DegForce 3 2
    (PropStar 3 11 2 (PropStar 5 11 0 (PropStar 7 11 1 (PropStar 9 11 1 (DegClear 11 1 (S 2 11
    (PropStar 2 11 0 (PropStar 4 10 2 (DegOver5 11 0) ) ) X (PropStar 2 4 2 (PropStar 4 11 0
    (DegOver5 4 1) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2 (S 9 11
    (PropStar 9 11 0 (PropStar 9 12 1 (PropStar 9 15 2 (PropStar 1 15 1 (PropStar 7 15 0 (Dead 6 15)
    ) ) ) ) ) (PropStar 9 11 1 (S 9 14 (PropStar 9 14 0 (PropStar 8 14 2 (PropStar 10 14 1
    (PropStar 1 14 2 (PropStar 3 14 0 (PropStar 3 9 1 (PropStar 2 9 2 (PropStar 2 13 0
    (PropStar 4 9 0 (PropStar 4 14 1 (PropStar 4 12 0 (PropStar 4 11 2 (PropStar 2 11 0 (Dead 10 11)
    ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 9 14 2 (PropStar 1 14 1 (PropStar 7 14 0 (PropStar 2 14 2
    (PropStar 5 14 0 (PropStar 5 7 2 (PropStar 5 10 0 (PropStar 5 9 1 (PropStar 8 10 2 (Dead 10 14)
    ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) ) (PropStar 3 10 2 (PropStar 1 10 1 (PropStar 5 10 0
    (PropStar 3 4 1 (PropStar 3 8 0 (S 1 9 X (PropStar 1 9 1 (PropStar 5 9 2 (PropStar 5 6 1
    (PropStar 2 9 0 (PropStar 2 4 2 (PropStar 3 4 1 (PropStar 5 7 0 (DegClear 1 1 (PropStar 1 3 2
    (PropStar 1 4 2 (DegForce 3 2 (PropStar 3 5 2 (PropStar 5 13 0 (PropStar 10 13 1
    (PropStar 3 10 2 (PropStar 10 11 0 (PropStar 5 11 1 (PropStar 5 14 2 (PropStar 8 14 0
    (PropStar 3 14 1 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2
    (PropStar 3 9 1 (PropStar 4 9 0 (S 9 12 (PropStar 9 12 0 (PropStar 4 12 1 (PropStar 3 12 0
    (PropStar 9 11 1 (PropStar 3 11 2 (PropStar 7 9 2 (DegForce 9 1 (PropStar 5 9 1 (PropStar 5 11 0
    (PropStar 2 5 2 (PropStar 10 11 1 (PropStar 10 13 0 (PropStar 10 14 2 (PropStar 8 14 0
    (PropStar 7 14 1 (Dead 3 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 12 1 (PropStar 3 12 0
    (S 1 14 X (PropStar 1 14 1 (DegClear 1 1 (PropStar 1 15 2 (PropStar 9 15 0 (PropStar 4 15 1
    (PropStar 3 15 0 (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 2 13 0 (PropStar 2 14 2
    (PropStar 2 9 0 (PropStar 4 8 1 (PropStar 5 14 0 (PropStar 10 14 2 (Dead 2 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 14 2 (PropStar 9 14 0 (PropStar 4 14 1 (PropStar 9 15 2 (PropStar 1 15 1
    (PropStar 7 15 0 (Dead 6 15) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 6 2
    (PropStar 3 8 0 (PropStar 3 9 1 (S 3 11 (PropStar 3 11 0 (PropStar 3 12 1 (PropStar 3 15 2
    (PropStar 1 15 1 (PropStar 6 15 0 (PropStar 7 15 2 (PropStar 10 15 1 (PropStar 1 10 2
    (PropStar 10 12 0 (Dead 12 13) ) ) ) ) ) ) ) ) ) (PropStar 3 11 1 (PropStar 9 11 0 (S 9 15 X
    (PropStar 9 15 1 (PropStar 9 12 2 (PropStar 1 9 1 (PropStar 1 15 2 (PropStar 3 15 0
    (PropStar 3 14 2 (PropStar 1 14 1 (DegUnder 9) ) ) ) ) ) ) ) (PropStar 9 15 2 (PropStar 6 15 0
    (PropStar 7 15 1 (PropStar 1 15 2 (PropStar 1 5 1 (S 1 10 X (PropStar 1 10 1 (DegClear 1 1
    (PropStar 1 14 2 (PropStar 3 14 0 (PropStar 3 15 1 (PropStar 3 7 2 (PropStar 7 13 0
    (PropStar 4 15 0 (PropStar 2 4 2 (PropStar 2 11 0 (PropStar 2 9 2 (Dead 9 15) ) ) ) ) ) ) ) ) )
    ) ) (PropStar 1 10 2 (PropStar 10 15 1 (PropStar 10 13 0 (Dead 12 13) ) ) ) ) ) ) ) ) ) ) ) ) X
    ) ) ) ) ) ) (PropStar 2 8 2 (PropStar 2 13 0 (S 5 8 (PropStar 5 8 0 (PropStar 5 7 2
    (PropStar 5 9 1 (PropStar 1 9 2 (PropStar 4 9 0 (PropStar 4 8 1 (DegForce 8 1 (PropStar 8 12 1
    (Dead 12 15) ) ) ) ) ) ) ) ) (PropStar 5 8 1 (PropStar 4 8 0 (S 1 14 X (PropStar 1 14 1
    (PropStar 2 14 2 (PropStar 8 14 0 (PropStar 4 14 1 (PropStar 4 12 0 (PropStar 4 11 2
    (PropStar 5 14 0 (PropStar 7 14 2 (PropStar 9 14 1 (PropStar 1 9 2 (Dead 4 9) ) ) ) ) ) ) ) ) )
    ) (PropStar 1 14 2 (S 8 14 (PropStar 8 14 0 (PropStar 4 14 1 (PropStar 3 14 0 (PropStar 4 12 0
    (PropStar 4 11 2 (S 3 15 X (PropStar 3 15 1 (PropStar 3 13 2 (PropStar 3 8 1 (PropStar 8 15 2
    (PropStar 6 15 0 (PropStar 10 15 1 (PropStar 10 13 0 (PropStar 10 12 2 (PropStar 1 10 1
    (Dead 2 10) ) ) ) ) ) ) ) ) ) (PropStar 3 15 2 (PropStar 1 15 1 (PropStar 5 15 0
    (PropStar 5 11 2 (PropStar 2 5 2 (PropStar 2 14 1 (PropStar 2 11 0 (PropStar 2 8 2
    (PropStar 8 12 1 (Dead 12 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 8 14 2 (PropStar 2 14 1
    (PropStar 6 14 0 (PropStar 3 6 2 (PropStar 10 14 1 (PropStar 2 10 0 (PropStar 2 12 2
    (PropStar 3 14 0 (PropStar 3 15 1 (PropStar 6 15 2 (PropStar 3 5 2 (PropStar 3 12 0
    (PropStar 3 11 1 (PropStar 3 8 0 (PropStar 3 9 1 (DegUnder 2) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) X ) ) ) ) ) (PropStar 2 6 2 (PropStar 2 8 1 (PropStar 2 11 0 (S 5 6 (PropStar 5 6 0
    (PropStar 5 7 2 (PropStar 5 10 1 (PropStar 1 10 2 (PropStar 4 10 0 (PropStar 4 6 1 (DegForce 6 1
    (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) (PropStar 5 6 1 (PropStar 4 6 0 (S 1 15 X
    (PropStar 1 15 1 (PropStar 2 15 2 (PropStar 6 15 0 (PropStar 4 15 1 (PropStar 4 12 0
    (PropStar 4 13 2 (PropStar 5 15 0 (PropStar 7 15 2 (PropStar 10 15 1 (PropStar 1 10 2
    (Dead 4 10) ) ) ) ) ) ) ) ) ) ) (PropStar 1 15 2 (S 6 15 (PropStar 6 15 0 (PropStar 4 15 1
    (PropStar 3 15 0 (PropStar 4 12 0 (PropStar 4 13 2 (S 3 14 X (PropStar 3 14 1 (PropStar 3 11 2
    (PropStar 3 6 1 (PropStar 6 14 2 (PropStar 8 14 0 (PropStar 9 14 1 (PropStar 9 11 0
    (PropStar 9 12 2 (PropStar 1 9 1 (Dead 2 9) ) ) ) ) ) ) ) ) ) (PropStar 3 14 2 (PropStar 1 14 1
    (PropStar 5 14 0 (PropStar 5 13 2 (PropStar 2 5 2 (PropStar 2 15 1 (PropStar 2 12 2
    (PropStar 2 13 0 (PropStar 2 14 2 (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    X (PropStar 6 15 2 (PropStar 2 15 1 (PropStar 8 15 0 (PropStar 3 8 2 (PropStar 9 15 1
    (PropStar 2 9 0 (PropStar 2 12 2 (PropStar 3 15 0 (PropStar 3 14 1 (PropStar 8 14 2
    (PropStar 3 5 2 (PropStar 3 12 0 (PropStar 3 13 1 (PropStar 3 6 0 (PropStar 3 10 1 (DegUnder 2)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) X (PropStar 2 7 2 (PropStar 5 7 0 (S 2 9
    (PropStar 2 9 0 (PropStar 2 10 1 (PropStar 1 10 2 (PropStar 3 10 0 (S 5 6 X (PropStar 5 6 1
    (S 4 7 (PropStar 4 7 0 (PropStar 4 6 2 (PropStar 4 8 1 (PropStar 5 8 2 (PropStar 4 11 0
    (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 10 12 1 (PropStar 4 15 2 (PropStar 1 15 1
    (PropStar 2 15 0 (PropStar 5 13 0 (PropStar 5 12 2 (Dead 8 12) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 3 4 1 (S 4 12 (PropStar 4 12 0 (S 4 6 (PropStar 4 6 0 (PropStar 4 5 1 (S 10 13
    (PropStar 10 13 0 (PropStar 10 12 1 (PropStar 10 14 2 (PropStar 1 14 1 (PropStar 7 14 0
    (Dead 8 14) ) ) ) ) ) (PropStar 10 13 1 (PropStar 4 13 2 (PropStar 2 13 0 (S 10 15
    (PropStar 10 15 0 (PropStar 6 15 2 (PropStar 9 15 1 (PropStar 9 13 2 (PropStar 7 10 2 (S 1 9 X
    (PropStar 1 9 1 (PropStar 1 15 2 (PropStar 3 15 1 (PropStar 3 9 2 (PropStar 3 12 0 (Dead 12 13)
    ) ) ) ) ) (PropStar 1 9 2 (PropStar 9 12 0 (PropStar 4 9 1 (Dead 3 9) ) ) ) ) ) ) ) ) ) X
    (PropStar 10 15 2 (PropStar 1 15 1 (PropStar 7 15 0 (PropStar 5 15 2 (PropStar 2 15 0
    (PropStar 5 10 0 (PropStar 6 9 2 (PropStar 9 15 1 (PropStar 1 9 2 (PropStar 9 12 0
    (PropStar 4 9 1 (Dead 3 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) X (PropStar 4 6 2
    (PropStar 4 11 1 (PropStar 4 8 0 (PropStar 4 9 1 (PropStar 3 9 2 (PropStar 9 11 0
    (PropStar 3 6 1 (PropStar 5 11 2 (PropStar 2 11 1 (PropStar 3 11 0 (PropStar 3 12 1
    (PropStar 3 15 2 (PropStar 1 15 1 (Dead 9 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 12 1
    (PropStar 3 12 0 (PropStar 10 12 1 (PropStar 4 10 0 (PropStar 4 6 2 (PropStar 4 9 1
    (PropStar 3 9 2 (PropStar 3 6 1 (PropStar 3 13 2 (PropStar 5 13 0 (PropStar 9 13 1
    (PropStar 9 11 0 (PropStar 9 15 2 (PropStar 6 15 0 (PropStar 3 7 0 (PropStar 3 8 1
    (PropStar 7 12 2 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X ) ) (PropStar 5 6 2
    (PropStar 3 6 1 (PropStar 5 8 1 (PropStar 5 11 0 (DegForce 6 1 (PropStar 6 12 1 (Dead 12 14) ) )
    ) ) ) ) ) ) ) ) ) (PropStar 2 9 1 (PropStar 1 9 2 (PropStar 3 9 0 (S 2 10 (PropStar 2 10 0
    (S 5 8 X (PropStar 5 8 1 (S 4 7 (PropStar 4 7 0 (PropStar 4 8 2 (PropStar 4 6 1 (PropStar 5 6 2
    (PropStar 4 13 0 (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 9 12 1 (PropStar 4 14 2
    (PropStar 1 14 1 (PropStar 2 14 0 (PropStar 5 11 0 (PropStar 5 12 2 (Dead 6 12) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 3 4 1 (S 4 12 (PropStar 4 12 0 (S 4 8 (PropStar 4 8 0 (PropStar 4 5 1
    (S 9 11 (PropStar 9 11 0 (PropStar 9 12 1 (PropStar 9 15 2 (PropStar 1 15 1 (PropStar 7 15 0
    (Dead 6 15) ) ) ) ) ) (PropStar 9 11 1 (PropStar 4 11 2 (PropStar 2 11 0 (S 9 14
    (PropStar 9 14 0 (PropStar 8 14 2 (PropStar 10 14 1 (PropStar 10 11 2 (PropStar 7 9 2 (S 1 10 X
    (PropStar 1 10 1 (PropStar 1 14 2 (PropStar 3 14 1 (PropStar 3 10 2 (PropStar 3 12 0
    (Dead 11 12) ) ) ) ) ) (PropStar 1 10 2 (PropStar 10 12 0 (PropStar 4 10 1 (Dead 3 10) ) ) ) ) )
    ) ) ) ) X (PropStar 9 14 2 (PropStar 1 14 1 (PropStar 7 14 0 (PropStar 5 14 2 (PropStar 2 14 0
    (PropStar 5 9 0 (PropStar 6 14 1 (PropStar 8 10 2 (PropStar 10 14 1 (PropStar 1 10 2
    (PropStar 10 12 0 (PropStar 4 10 1 (Dead 3 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) X
    (PropStar 4 8 2 (PropStar 4 13 1 (PropStar 4 6 0 (PropStar 4 10 1 (PropStar 3 10 2
    (PropStar 10 13 0 (PropStar 3 8 1 (PropStar 5 13 2 (PropStar 2 13 1 (PropStar 3 13 0
    (PropStar 3 12 1 (PropStar 3 14 2 (PropStar 1 14 1 (Dead 10 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 4 12 1 (PropStar 3 12 0 (PropStar 9 12 1 (PropStar 4 9 0 (PropStar 4 8 2
    (PropStar 4 10 1 (PropStar 3 10 2 (PropStar 3 7 0 (PropStar 3 8 1 (PropStar 3 11 2
    (PropStar 5 11 0 (PropStar 3 6 1 (PropStar 10 11 1 (PropStar 10 13 0 (PropStar 7 10 2
    (Dead 10 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X ) ) (PropStar 5 8 2 (PropStar 3 8 1
    (PropStar 5 6 1 (PropStar 5 13 0 (DegForce 8 1 (PropStar 8 12 1 (Dead 12 15) ) ) ) ) ) ) ) )
    (PropStar 2 10 1 (PropStar 3 10 2 (Dead 1 10) ) ) X ) ) ) ) X ) ) ) ) ) ) ) (PropStar 1 7 2
    (PropStar 1 2 1 (PropStar 1 5 1 (S 2 9 (PropStar 2 9 0 (PropStar 2 10 2 (PropStar 2 8 1
    (PropStar 5 10 0 (PropStar 5 9 2 (PropStar 5 6 1 (S 9 11 (PropStar 9 11 0 (PropStar 2 11 2
    (PropStar 10 11 1 (PropStar 10 13 0 (PropStar 5 13 2 (PropStar 10 14 2 (PropStar 8 14 0
    (PropStar 7 14 1 (PropStar 9 13 1 (PropStar 9 15 2 (PropStar 6 15 0 (PropStar 7 15 1
    (DegForce 11 2 (PropStar 3 11 2 (DegForce 13 2 (PropStar 4 13 2 (DegClear 7 2 (PropStar 7 12 0
    (S 3 9 (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 3 4 1 (PropStar 4 10 0 (PropStar 4 6 2 (S 2 6
    (PropStar 2 6 0 (PropStar 2 7 1 (PropStar 2 15 2 (PropStar 10 15 1 (PropStar 3 7 0
    (PropStar 10 12 2 (PropStar 8 12 1 (PropStar 1 3 2 (PropStar 2 12 0 (PropStar 2 3 1
    (PropStar 3 13 0 (S 1 12 X (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 3 14 1 (PropStar 4 14 0
    (PropStar 4 8 1 (PropStar 4 15 1 (PropStar 5 8 0 (PropStar 6 9 2 (PropStar 3 5 2
    (PropStar 11 12 0 (PropStar 5 7 1 (Iso true [0,1,10,8,15,12,11,7,13,2,3,14,6,9,5,4]) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 3 14 2 (PropStar 1 14 1 (PropStar 4 12 0
    (PropStar 4 7 1 (PropStar 4 11 1 (PropStar 5 7 0 (PropStar 6 9 2 (PropStar 14 15 0
    (PropStar 5 8 1 (Iso false [0,3,4,5,1,2,10,9,8,7,6,12,13,14,15,11]) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) (PropStar 2 6 1 (PropStar 2 13 0 (PropStar 2 14 1 (PropStar 2 12 2
    (PropStar 10 12 1 (PropStar 1 3 2 (PropStar 3 6 0 (PropStar 3 7 1 (PropStar 3 15 2
    (PropStar 1 15 1 (PropStar 4 7 0 (PropStar 4 12 1 (PropStar 4 8 1 (PropStar 5 8 0
    (PropStar 6 9 2 (PropStar 11 15 0 (PropStar 1 4 2 (PropStar 2 4 2 (PropStar 3 12 0
    (PropStar 5 7 1 (Iso false [0,3,2,1,5,4,8,9,10,6,7,14,13,12,11,15]) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 3 9 1 (PropStar 3 13 0 (DegForce 9 0 (PropStar 4 9 0
    (DegUnder 10) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 11 1 (S 9 14
    (PropStar 9 14 0 (PropStar 8 14 2 (PropStar 10 14 1 (PropStar 1 14 2 (PropStar 9 13 2
    (PropStar 5 13 0 (PropStar 10 13 1 (DegForce 14 2 (PropStar 5 14 2 (Dead 2 14) ) ) ) ) ) ) ) ) )
    X (PropStar 9 14 2 (S 5 14 (PropStar 5 14 0 (PropStar 5 13 2 (PropStar 9 13 0 (PropStar 2 13 1
    (PropStar 3 13 0 (PropStar 3 9 1 (PropStar 10 13 1 (DegClear 13 0 (DegClear 13 1
    (PropStar 4 13 2 (S 1 12 X (PropStar 1 12 1 (PropStar 1 15 2 (PropStar 9 12 2 (PropStar 1 14 2
    (PropStar 3 14 1 (PropStar 5 12 0 (PropStar 10 12 2 (PropStar 2 12 0 (PropStar 2 11 2
    (PropStar 2 6 0 (PropStar 5 11 1 (PropStar 4 11 0 (PropStar 4 15 1 (PropStar 5 8 0
    (PropStar 5 7 1 (PropStar 4 7 0 (PropStar 5 15 2 (PropStar 2 15 0 (PropStar 7 14 1
    (PropStar 3 7 0 (PropStar 6 8 2 (PropStar 11 15 0 (PropStar 2 10 2 (PropStar 3 14 1
    (PropStar 4 6 2 (PropStar 4 8 1 (Iso false [0,4,3,2,1,5,10,6,7,8,9,13,14,15,11,12]) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 9 12 2
    (PropStar 1 3 2 (PropStar 1 14 1 (PropStar 10 14 2 (PropStar 8 14 0 (PropStar 5 8 1
    (PropStar 4 8 0 (DegOver5 9 2) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 5 14 1
    (PropStar 6 14 0 (PropStar 7 14 1 (PropStar 1 14 2 (PropStar 4 14 0 (PropStar 4 6 2
    (PropStar 4 15 1 (PropStar 6 15 2 (PropStar 2 4 2 (PropStar 5 7 0 (DegForce 4 2 (PropStar 4 12 2
    (PropStar 1 12 1 (PropStar 2 12 0 (PropStar 2 13 1 (PropStar 2 6 0 (PropStar 2 7 1
    (PropStar 1 15 2 (PropStar 3 7 0 (PropStar 3 8 2 (PropStar 3 13 0 (PropStar 2 10 2
    (DegOver5 14 1) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) X ) ) ) ) ) ) ) X
    (PropStar 2 9 2 (PropStar 5 9 0 (PropStar 5 10 2 (PropStar 5 8 1 (PropStar 2 10 0
    (PropStar 2 6 1 (S 9 11 (PropStar 9 11 0 (PropStar 5 11 2 (PropStar 10 11 1 (PropStar 10 13 0
    (PropStar 2 13 2 (PropStar 10 14 2 (PropStar 8 14 0 (PropStar 7 14 1 (PropStar 9 13 1
    (PropStar 9 15 2 (PropStar 6 15 0 (PropStar 7 15 1 (DegForce 11 2 (PropStar 4 11 2
    (DegForce 13 2 (PropStar 3 13 2 (DegClear 7 2 (PropStar 7 12 0 (S 3 10 (PropStar 3 10 0
    (PropStar 3 6 2 (PropStar 3 4 1 (PropStar 4 9 0 (PropStar 4 8 2 (S 2 7 (PropStar 2 7 0
    (PropStar 2 8 1 (PropStar 3 8 0 (PropStar 3 7 1 (PropStar 3 14 2 (PropStar 1 14 1
    (PropStar 1 12 2 (PropStar 4 7 0 (PropStar 4 12 1 (PropStar 4 6 1 (PropStar 5 6 0
    (PropStar 6 12 2 (PropStar 8 12 1 (PropStar 8 15 2 (PropStar 13 14 0 (PropStar 1 10 1
    (PropStar 1 3 2 (PropStar 11 15 0 (PropStar 2 4 2 (PropStar 2 5 2 (PropStar 5 7 1
    (Iso false [0,3,2,1,5,4,10,9,8,7,6,12,13,14,15,11]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 2 7 1 (PropStar 2 15 0 (PropStar 2 11 1 (PropStar 2 14 2 (PropStar 9 14 1
    (PropStar 3 7 0 (PropStar 9 12 2 (PropStar 6 12 1 (PropStar 1 3 2 (PropStar 3 11 0 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 15 2 (PropStar 3 15 1 (PropStar 4 15 0 (PropStar 4 6 1
    (PropStar 4 14 1 (PropStar 5 6 0 (PropStar 8 10 2 (PropStar 3 5 2 (PropStar 12 13 0
    (PropStar 5 7 1 (Iso true [0,1,10,8,15,12,13,7,11,3,2,9,6,14,4,5]) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 3 15 2 (PropStar 1 15 1 (PropStar 4 12 0
    (PropStar 4 7 1 (PropStar 4 13 1 (PropStar 5 7 0 (PropStar 8 10 2 (PropStar 14 15 0
    (PropStar 5 6 1 (Iso false [0,3,4,5,1,2,8,9,10,6,7,14,13,12,11,15]) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 3 10 1 (PropStar 3 11 0 (DegForce 9 0 (PropStar 4 9 0
    (DegUnder 10) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 9 11 1 (S 9 14
    (PropStar 9 14 0 (PropStar 8 14 2 (PropStar 10 14 1 (PropStar 1 14 2 (PropStar 9 13 2
    (PropStar 2 13 0 (PropStar 10 13 1 (DegForce 14 2 (PropStar 2 14 2 (Dead 5 14) ) ) ) ) ) ) ) ) )
    X (PropStar 9 14 2 (S 2 14 (PropStar 2 14 0 (PropStar 2 13 2 (PropStar 9 13 0 (PropStar 5 13 1
    (PropStar 4 13 0 (PropStar 4 9 1 (PropStar 10 13 1 (DegClear 13 0 (DegClear 13 1
    (PropStar 3 13 2 (S 1 12 X (PropStar 1 12 1 (PropStar 1 15 2 (PropStar 9 12 2 (PropStar 1 14 2
    (PropStar 4 14 1 (PropStar 2 12 0 (PropStar 10 12 2 (PropStar 3 14 0 (PropStar 3 15 1
    (PropStar 2 15 2 (PropStar 5 15 0 (PropStar 5 11 2 (PropStar 5 6 0 (PropStar 2 11 1
    (PropStar 2 8 0 (PropStar 2 7 1 (PropStar 3 7 0 (PropStar 3 11 0 (PropStar 7 14 1
    (PropStar 4 7 0 (PropStar 6 8 2 (PropStar 11 15 0 (PropStar 3 4 1 (PropStar 3 6 2
    (PropStar 3 8 1 (PropStar 4 6 1 (PropStar 5 10 2
    (Iso false [0,4,3,2,1,5,7,6,10,9,8,15,14,13,12,11]) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 12 2 (PropStar 4 12 1 (PropStar 9 12 2 (PropStar 1 4 2 (PropStar 1 14 1
    (PropStar 10 14 2 (PropStar 8 14 0 (PropStar 2 8 1 (PropStar 3 8 0 (DegOver5 9 2) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 14 1 (PropStar 6 14 0 (PropStar 7 14 1 (PropStar 1 14 2
    (PropStar 3 14 0 (PropStar 3 6 2 (PropStar 3 15 1 (PropStar 6 15 2 (PropStar 2 7 0
    (PropStar 3 5 2 (DegForce 2 1 (PropStar 2 3 1 (PropStar 3 8 0 (PropStar 3 9 1 (PropStar 9 15 0
    (PropStar 4 15 2 (PropStar 1 15 1 (PropStar 10 15 2 (Dead 5 15) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) X ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )

theorem check_clebsch16_normal : ∃ t : KTree, checkKTree 16 initDom16 t = true :=
  ⟨clebsch16Tree, by decide +kernel⟩

private def k15DeficientTree : KTree :=
    (PropStar 1 10 0 (S 1 3 X (PropStar 1 3 1 (PropStar 1 2 2 (PropStar 1 3 1 (S 1 6 X
    (PropStar 1 6 1 (S 1 11 X (PropStar 1 11 1 (PropStar 1 2 2 (S 2 13 (PropStar 2 13 0
    (PropStar 2 14 1 (PropStar 2 12 2 (PropStar 1 12 1 (PropStar 4 12 0 (PropStar 4 11 2
    (PropStar 3 11 0 (PropStar 2 11 0 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8
    (PropStar 2 8 0 (PropStar 2 9 1 (PropStar 9 14 0 (PropStar 8 13 1 (PropStar 8 11 2
    (PropStar 6 11 0 (PropStar 3 6 2 (Dead 6 12) ) ) ) ) ) ) ) (PropStar 2 8 1 (PropStar 8 14 0
    (PropStar 9 14 1 (PropStar 2 9 0 (PropStar 9 11 2 (PropStar 6 11 0 (PropStar 3 6 2 (Dead 6 12) )
    ) ) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 13 1 (S 2 10 (PropStar 2 10 0 (PropStar 2 14 1
    (PropStar 2 4 2 (PropStar 4 11 0 (S 2 12 (S 1 12 X (PropStar 1 12 1 (PropStar 3 4 2
    (PropStar 3 12 0 (PropStar 3 4 2 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8
    (PropStar 2 8 0 (PropStar 2 9 1 (PropStar 9 13 0 (Dead 13 14) ) ) ) (PropStar 2 8 1
    (PropStar 8 13 0 (Dead 13 14) ) ) X ) ) ) ) ) ) ) ) (S 3 6 (PropStar 3 6 0 (S 1 8 X
    (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (S 4 6 (PropStar 4 6 0 (PropStar 6 11 2
    (PropStar 8 11 0 (PropStar 4 8 2 (PropStar 3 8 0 (PropStar 9 11 1 (PropStar 9 13 0 (Dead 13 14)
    ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 8 0 (PropStar 8 11 2 (PropStar 6 11 0
    (PropStar 5 11 1 (PropStar 3 11 2 (PropStar 3 8 0 (S 2 9 (PropStar 2 9 0 (PropStar 9 12 1
    (PropStar 9 14 0 (PropStar 2 8 1 (PropStar 5 14 2 (Dead 8 14) ) ) ) ) ) (PropStar 2 9 1
    (PropStar 9 13 0 (Dead 13 14) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (S 4 6 (PropStar 4 6 0 (PropStar 6 11 2 (PropStar 9 11 0 (PropStar 4 9 2
    (PropStar 3 9 0 (PropStar 8 11 1 (PropStar 8 13 0 (Dead 13 14) ) ) ) ) ) ) ) X (PropStar 4 6 2
    (PropStar 4 9 0 (PropStar 9 11 2 (PropStar 6 11 0 (PropStar 7 11 1 (PropStar 3 11 2
    (PropStar 3 9 0 (S 2 8 (PropStar 2 8 0 (PropStar 8 12 1 (PropStar 8 14 0 (PropStar 2 9 1
    (PropStar 7 14 2 (Dead 9 14) ) ) ) ) ) (PropStar 2 8 1 (PropStar 8 13 0 (Dead 13 14) ) ) X ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 11 2 (PropStar 3 11 0 (S 1 8
    X (PropStar 1 8 1 (PropStar 8 11 0 (Dead 3 11) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 11 0 (Dead 3 11) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 12 2 (PropStar 1 12 1
    (Dead 4 12) ) ) ) ) ) ) ) X (PropStar 2 4 2 (S 4 11 (PropStar 4 11 0 (PropStar 4 10 1
    (PropStar 4 12 2 (S 3 12 (PropStar 3 12 0 (PropStar 3 4 2 (PropStar 4 13 0 (S 3 6
    (PropStar 3 6 0 (S 1 12 X (PropStar 1 6 1 (PropStar 6 12 2 (PropStar 4 6 0 (PropStar 6 11 2
    (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8 (PropStar 2 8 0 (PropStar 2 9 1
    (PropStar 9 13 0 (PropStar 9 12 1 (Dead 12 14) ) ) ) ) (PropStar 2 8 1 (PropStar 8 13 0
    (PropStar 8 12 1 (Dead 12 14) ) ) ) X ) ) ) ) ) ) ) ) (S 6 11 (PropStar 6 11 0 (PropStar 4 6 2
    (PropStar 6 12 1 (PropStar 6 10 2 (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 4 9 1
    (PropStar 1 9 2 (PropStar 9 10 0 (PropStar 9 14 1 (PropStar 9 12 0 (PropStar 3 11 2
    (PropStar 3 9 1 (PropStar 2 9 0 (PropStar 2 12 1 (PropStar 2 6 0 (PropStar 4 14 2 (Dead 6 14) )
    ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0
    (PropStar 9 11 2 (PropStar 3 9 0 (PropStar 7 11 1 (PropStar 4 8 1 (PropStar 8 10 0
    (PropStar 8 14 1 (PropStar 4 14 2 (PropStar 6 14 0 (PropStar 7 14 2 (PropStar 3 14 1
    (PropStar 3 5 2 (Dead 5 8) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 11 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 11 0 (PropStar 4 8 2 (PropStar 4 6 0 (PropStar 9 11 1
    (PropStar 1 9 2 (PropStar 9 13 0 (Dead 13 14) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 9 11 0 (PropStar 4 9 2 (PropStar 4 6 0 (PropStar 8 11 1
    (PropStar 8 13 0 (Dead 13 14) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 6 2 (PropStar 6 11 0
    (Dead 4 11) ) ) ) ) ) ) (PropStar 3 12 1 (PropStar 2 12 0 (S 6 11 (PropStar 6 11 0
    (PropStar 4 6 2 (PropStar 3 6 0 (PropStar 6 12 1 (PropStar 6 10 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 4 8 0 (PropStar 8 11 2 (PropStar 4 9 1 (PropStar 1 9 2 (PropStar 9 10 0
    (PropStar 9 14 1 (PropStar 9 12 0 (PropStar 2 9 1 (Dead 9 13) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 11 2 (PropStar 7 11 1 (PropStar 3 9 0
    (PropStar 4 8 1 (PropStar 8 10 0 (PropStar 8 14 1 (PropStar 8 12 0 (PropStar 2 8 1 (Dead 8 13) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 11 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 11 0
    (PropStar 4 8 2 (PropStar 3 8 0 (PropStar 9 11 1 (PropStar 1 9 2 (PropStar 9 13 0 (Dead 13 14) )
    ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 11 0 (PropStar 4 9 2
    (PropStar 3 9 0 (PropStar 4 6 0 (PropStar 8 11 1 (PropStar 8 13 0 (Dead 13 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) X ) ) ) ) X (PropStar 4 11 2 (PropStar 3 11 0 (PropStar 2 11 0 (S 3 12 X
    (PropStar 3 12 1 (PropStar 2 12 2 (Dead 1 12) ) ) (PropStar 3 4 2 (S 6 11 (PropStar 6 11 0
    (PropStar 3 6 2 (PropStar 6 12 1 (PropStar 6 10 2 (PropStar 2 6 1 (PropStar 1 2 2 (Dead 2 12) )
    ) ) ) ) ) X (PropStar 6 11 2 (PropStar 4 6 0 (S 8 11 (PropStar 8 11 0 (PropStar 9 11 1
    (PropStar 1 9 2 (PropStar 9 13 0 (Dead 13 14) ) ) ) ) (PropStar 8 11 1 (PropStar 1 8 2
    (PropStar 8 13 0 (Dead 13 14) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) (PropStar 1 2 2 (S 1 12
    X (PropStar 1 12 1 (PropStar 1 2 2 (S 2 11 (PropStar 2 11 0 (S 4 12 (PropStar 4 12 0 (S 1 13 X
    (PropStar 1 13 1 (PropStar 4 13 2 (PropStar 3 13 0 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2
    (S 8 11 (PropStar 8 11 0 (PropStar 9 11 1 (PropStar 9 14 0 (PropStar 9 13 2 (PropStar 6 13 0
    (PropStar 3 6 2 (Dead 6 12) ) ) ) ) ) ) (PropStar 8 11 1 (PropStar 8 14 0 (PropStar 8 13 2
    (PropStar 6 13 0 (PropStar 3 6 2 (Dead 6 12) ) ) ) ) ) X ) ) ) ) ) ) ) (PropStar 1 2 2 (S 2 13
    (PropStar 2 13 0 (PropStar 2 14 1 (S 3 6 (PropStar 3 6 0 (S 1 8 X (PropStar 1 8 1 (DegClear 1 1
    (PropStar 1 9 2 (S 4 6 (PropStar 4 6 0 (PropStar 6 12 2 (PropStar 8 12 0 (PropStar 4 8 2
    (PropStar 3 8 0 (PropStar 9 12 1 (PropStar 9 14 0 (PropStar 9 10 2 (PropStar 7 10 1
    (PropStar 7 12 2 (PropStar 3 7 1 (PropStar 2 7 0 (PropStar 2 14 1 (PropStar 8 14 2
    (PropStar 6 14 0 (PropStar 5 14 1 (Dead 4 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2
    (PropStar 4 8 0 (PropStar 8 12 2 (PropStar 6 12 0 (PropStar 5 12 1 (PropStar 5 10 2
    (PropStar 7 10 1 (PropStar 7 12 2 (PropStar 3 7 1 (PropStar 2 7 0 (PropStar 2 14 1
    (PropStar 3 12 2 (PropStar 3 8 0 (PropStar 5 7 2 (S 2 9 (PropStar 2 9 0 (PropStar 9 11 1
    (Dead 11 13) ) ) (PropStar 2 9 1 (PropStar 9 14 0 (PropStar 5 14 2 (Dead 8 14) ) ) ) X ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 4 6 (PropStar 4 6 0
    (PropStar 6 12 2 (PropStar 9 12 0 (PropStar 4 9 2 (PropStar 3 9 0 (PropStar 8 12 1
    (PropStar 8 14 0 (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 5 12 2 (PropStar 3 5 1
    (PropStar 2 5 0 (PropStar 2 14 1 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 7 14 1 (Dead 4 14)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 9 0 (PropStar 9 12 2
    (PropStar 6 12 0 (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 5 12 2
    (PropStar 3 5 1 (PropStar 2 5 0 (PropStar 2 14 1 (PropStar 3 12 2 (PropStar 3 9 0
    (PropStar 5 7 2 (S 2 8 (PropStar 2 8 0 (PropStar 8 11 1 (Dead 11 13) ) ) (PropStar 2 8 1
    (PropStar 8 14 0 (PropStar 7 14 2 (Dead 9 14) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    X (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 12 2 (PropStar 3 12 0 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 12 0 (Dead 3 12) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0
    (Dead 3 12) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 13 1 (PropStar 2 4 2 (S 3 6 (PropStar 3 6 0
    (S 3 12 (PropStar 3 12 0 (PropStar 6 12 2 (PropStar 3 4 2 (PropStar 4 13 1 (PropStar 3 4 2
    (PropStar 3 11 1 (PropStar 4 10 0 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 4 8 2
    (Dead 3 8) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 4 9 2
    (Dead 3 9) ) ) ) ) ) ) ) ) ) ) ) ) ) X (S 4 13 X (PropStar 4 13 1 (PropStar 3 4 2
    (PropStar 4 10 0 (S 6 12 (PropStar 6 12 0 (PropStar 4 6 2 (PropStar 6 11 1 (PropStar 6 13 2
    (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 4 9 1 (PropStar 9 13 0 (PropStar 1 9 2
    (PropStar 8 13 1 (PropStar 8 10 2 (PropStar 2 8 0 (PropStar 9 14 1 (PropStar 3 12 2
    (PropStar 4 14 2 (PropStar 6 14 0 (PropStar 3 14 1 (PropStar 3 9 0 (Dead 8 9) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 12 2
    (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 5 12 2 (PropStar 3 5 1
    (PropStar 3 9 0 (PropStar 4 8 1 (PropStar 8 13 0 (PropStar 8 14 1 (Dead 12 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 4 8 2
    (PropStar 4 6 0 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 9 13 1
    (PropStar 2 9 0 (Dead 9 11) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 12 0 (PropStar 4 9 2 (PropStar 4 6 0 (PropStar 8 12 1 (PropStar 8 14 0
    (PropStar 8 13 1 (PropStar 2 8 0 (Dead 8 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 4 2
    (PropStar 3 13 0 (S 4 6 (PropStar 4 6 0 (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 12 0 (PropStar 4 8 2 (PropStar 8 13 1 (PropStar 8 11 2 (PropStar 9 12 1
    (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 2 8 0 (PropStar 2 9 1 (Dead 9 13) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 4 9 2 (PropStar 9 13 1
    (PropStar 9 11 2 (PropStar 2 9 0 (PropStar 2 8 1 (PropStar 8 13 0 (PropStar 8 14 1 (Dead 12 14)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 6 13 1 (PropStar 2 6 0 (PropStar 6 11 2
    (PropStar 4 11 1 (DegForce 6 1 (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 8 12 2
    (PropStar 3 8 0 (PropStar 4 9 1 (PropStar 9 11 0 (PropStar 1 9 2 (PropStar 2 9 1 (PropStar 3 9 2
    (PropStar 9 12 1 (PropStar 9 14 0 (Dead 13 14) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 12 2 (PropStar 3 9 0 (PropStar 6 12 0
    (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 2 7 1 (PropStar 3 7 2 (PropStar 5 10 1
    (PropStar 3 10 0 (PropStar 2 12 2 (PropStar 2 3 1 (Dead 3 5) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) X (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 12 2 (PropStar 3 12 0
    (PropStar 3 13 2 (PropStar 4 13 1 (PropStar 4 10 0 (PropStar 3 4 2 (PropStar 3 11 1 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 12 0 (Dead 3 12) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 12 0 (Dead 3 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) X (PropStar 4 12 2
    (PropStar 2 12 1 (PropStar 3 12 0 (PropStar 2 4 2 (PropStar 2 14 0 (S 3 13 X (PropStar 3 13 1
    (PropStar 2 13 2 (Dead 1 13) ) ) (PropStar 3 4 2 (S 4 6 (PropStar 4 6 0 (S 1 13 X
    (PropStar 1 13 1 (PropStar 4 13 0 (PropStar 6 13 2 (PropStar 3 6 0 (PropStar 6 12 2
    (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8 (PropStar 2 8 0 (PropStar 8 11 1
    (Dead 11 14) ) ) (PropStar 2 8 1 (PropStar 8 12 0 (PropStar 8 13 1 (Dead 11 13) ) ) ) X ) ) ) )
    ) ) ) ) ) (PropStar 1 2 2 (S 6 12 (PropStar 6 12 0 (PropStar 3 6 2 (PropStar 6 13 1
    (PropStar 6 11 2 (PropStar 3 11 1 (DegForce 6 1 (S 1 8 X (PropStar 1 8 1 (PropStar 3 8 0
    (PropStar 3 9 1 (PropStar 9 11 0 (PropStar 2 9 2 (Dead 1 9) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 3 9 0 (PropStar 3 8 1 (PropStar 8 11 0 (Dead 2 11) ) ) )
    ) ) ) ) ) ) ) ) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 3 8 2
    (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (Dead 2 14) ) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 3 9 2 (PropStar 8 12 1 (PropStar 8 14 0
    (Dead 2 14) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 6 12 0 (Dead 3 12) ) ) ) ) ) )
    ) ) ) ) ) ) (PropStar 2 11 1 (PropStar 2 14 0 (PropStar 2 13 2 (PropStar 1 13 1 (PropStar 4 13 0
    (PropStar 4 12 2 (PropStar 3 12 0 (PropStar 3 4 2 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2
    (S 2 8 (PropStar 2 8 0 (PropStar 2 9 1 (PropStar 9 11 0 (PropStar 8 11 1 (Dead 11 14) ) ) ) )
    (PropStar 2 8 1 (PropStar 8 11 0 (PropStar 9 11 1 (PropStar 9 14 0 (Dead 2 14) ) ) ) ) X ) ) ) )
    ) ) ) ) ) ) ) ) X ) ) ) (PropStar 1 2 2 (S 2 12 (PropStar 2 12 0 (PropStar 2 11 1
    (PropStar 2 13 2 (PropStar 1 13 1 (PropStar 4 13 0 (S 2 14 (PropStar 2 14 0 (S 1 14 X
    (PropStar 1 14 1 (PropStar 3 4 2 (PropStar 3 14 0 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2
    (S 2 8 (PropStar 2 8 0 (PropStar 2 9 1 (PropStar 9 11 0 (PropStar 8 11 1 (PropStar 8 14 2
    (PropStar 6 14 0 (PropStar 3 6 2 (Dead 6 13) ) ) ) ) ) ) ) (PropStar 2 8 1 (PropStar 8 11 0
    (PropStar 9 11 1 (PropStar 2 9 0 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 3 6 2 (Dead 6 13) )
    ) ) ) ) ) ) X ) ) ) ) ) ) ) (S 3 6 (PropStar 3 6 0 (S 1 8 X (PropStar 1 8 1 (DegClear 1 1
    (PropStar 1 9 2 (S 4 6 (PropStar 4 6 0 (PropStar 6 13 2 (PropStar 8 13 0 (PropStar 4 8 2
    (PropStar 3 8 0 (PropStar 9 13 1 (PropStar 9 11 0 (PropStar 9 10 2 (PropStar 7 10 1
    (PropStar 7 13 2 (PropStar 3 7 1 (PropStar 2 7 0 (PropStar 2 11 1 (PropStar 8 11 2
    (PropStar 6 11 0 (PropStar 5 11 1 (Dead 4 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2
    (PropStar 4 8 0 (PropStar 8 13 2 (PropStar 6 13 0 (PropStar 5 13 1 (PropStar 5 10 2
    (PropStar 7 10 1 (PropStar 7 13 2 (PropStar 3 7 1 (PropStar 2 7 0 (PropStar 2 11 1
    (PropStar 3 13 2 (PropStar 3 8 0 (PropStar 5 7 2 (S 2 9 (PropStar 2 9 0 (PropStar 9 12 1
    (Dead 12 14) ) ) (PropStar 2 9 1 (PropStar 9 11 0 (PropStar 5 11 2 (Dead 8 11) ) ) ) X ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 4 6 (PropStar 4 6 0
    (PropStar 6 13 2 (PropStar 9 13 0 (PropStar 4 9 2 (PropStar 3 9 0 (PropStar 8 13 1
    (PropStar 8 11 0 (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 5 13 2 (PropStar 3 5 1
    (PropStar 2 5 0 (PropStar 2 11 1 (PropStar 9 11 2 (PropStar 6 11 0 (PropStar 7 11 1 (Dead 4 11)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 9 0 (PropStar 9 13 2
    (PropStar 6 13 0 (PropStar 7 13 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 5 13 2
    (PropStar 3 5 1 (PropStar 2 5 0 (PropStar 2 11 1 (PropStar 3 13 2 (PropStar 3 9 0
    (PropStar 5 7 2 (S 2 8 (PropStar 2 8 0 (PropStar 8 12 1 (Dead 12 14) ) ) (PropStar 2 8 1
    (PropStar 8 11 0 (PropStar 7 11 2 (Dead 9 11) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    X (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 13 2 (PropStar 3 13 0 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 13 0 (Dead 3 13) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0
    (Dead 3 13) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 14 2 (PropStar 1 14 1 (Dead 4 14) ) ) ) ) ) )
    ) ) (PropStar 2 12 1 (S 2 10 (PropStar 2 10 0 (PropStar 2 11 1 (PropStar 2 14 2 (PropStar 1 14 1
    (PropStar 4 14 0 (S 2 13 (S 1 13 X (PropStar 1 13 1 (PropStar 3 4 2 (PropStar 3 13 0
    (PropStar 3 4 2 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8 (PropStar 2 8 0
    (PropStar 2 9 1 (PropStar 9 11 0 (Dead 11 12) ) ) ) (PropStar 2 8 1 (PropStar 8 11 0
    (Dead 11 12) ) ) X ) ) ) ) ) ) ) ) (S 3 6 (PropStar 3 6 0 (S 1 8 X (PropStar 1 8 1 (DegClear 1 1
    (PropStar 1 9 2 (S 4 6 (PropStar 4 6 0 (PropStar 6 14 2 (PropStar 8 14 0 (PropStar 4 8 2
    (PropStar 3 8 0 (PropStar 9 14 1 (PropStar 9 11 0 (Dead 11 12) ) ) ) ) ) ) ) X (PropStar 4 6 2
    (PropStar 4 8 0 (PropStar 8 14 2 (PropStar 6 14 0 (PropStar 5 14 1 (PropStar 3 14 2
    (PropStar 3 8 0 (S 2 9 (PropStar 2 9 0 (PropStar 9 13 1 (PropStar 9 11 0 (PropStar 2 8 1
    (PropStar 5 11 2 (Dead 8 11) ) ) ) ) ) (PropStar 2 9 1 (PropStar 9 11 0 (Dead 11 12) ) ) X ) ) )
    ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 4 6 (PropStar 4 6 0
    (PropStar 6 14 2 (PropStar 9 14 0 (PropStar 4 9 2 (PropStar 3 9 0 (PropStar 8 14 1
    (PropStar 8 11 0 (Dead 11 12) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 9 0 (PropStar 9 14 2
    (PropStar 6 14 0 (PropStar 7 14 1 (PropStar 3 14 2 (PropStar 3 9 0 (S 2 8 (PropStar 2 8 0
    (PropStar 8 13 1 (PropStar 8 11 0 (PropStar 2 9 1 (PropStar 7 11 2 (Dead 9 11) ) ) ) ) )
    (PropStar 2 8 1 (PropStar 8 11 0 (Dead 11 12) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 14 2 (PropStar 3 14 0 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 14 0 (Dead 3 14) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 14 0
    (Dead 3 14) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 13 2 (PropStar 1 13 1 (Dead 4 13) ) ) ) ) ) ) )
    ) X (PropStar 2 4 2 (S 2 14 (PropStar 2 14 0 (S 2 13 X (PropStar 2 13 1 (S 3 6 (PropStar 3 6 0
    (S 3 5 X (PropStar 2 3 1 (S 5 10 X (PropStar 5 10 1 (S 3 12 (PropStar 3 12 0 (PropStar 3 4 2
    (S 4 13 (PropStar 4 13 0 (S 1 14 X (PropStar 1 14 1 (PropStar 3 4 2 (PropStar 3 14 0
    (PropStar 6 14 2 (PropStar 4 6 0 (S 8 14 (PropStar 8 14 0 (PropStar 9 14 1 (PropStar 1 9 2
    (PropStar 9 11 0 (Dead 11 12) ) ) ) ) (PropStar 8 14 1 (PropStar 1 8 2 (PropStar 8 11 0
    (Dead 11 12) ) ) ) X ) ) ) ) ) ) (S 1 8 X (PropStar 1 8 1 (S 4 6 (PropStar 4 6 0 (S 1 9 X
    (PropStar 1 9 1 (DegClear 1 1 (S 3 8 (PropStar 3 8 0 (PropStar 3 9 2 (PropStar 4 9 0
    (PropStar 9 13 1 (PropStar 4 8 2 (PropStar 2 3 1 (PropStar 4 5 1 (PropStar 4 10 0
    (PropStar 9 10 2 (PropStar 2 9 0 (PropStar 9 11 2 (PropStar 3 11 1 (PropStar 7 11 0
    (PropStar 2 7 2 (Dead 5 7) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 8 2 (PropStar 4 8 0
    (PropStar 4 9 2 (PropStar 8 13 1 (PropStar 3 9 0 (S 2 5 (PropStar 2 5 0 (PropStar 2 9 1
    (PropStar 9 12 2 (PropStar 4 12 1 (PropStar 4 10 0 (PropStar 6 12 1 (PropStar 6 10 2 (Dead 2 10)
    ) ) ) ) ) ) ) X (PropStar 2 5 2 (PropStar 2 8 0 (PropStar 2 7 1 (PropStar 8 11 2 (PropStar 2 9 1
    (PropStar 9 12 2 (PropStar 6 12 1 (PropStar 7 12 0 (PropStar 7 13 2 (Dead 3 13) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2 (DegForce 1 1 (PropStar 1 13 1 (PropStar 6 13 2
    (PropStar 8 13 0 (PropStar 4 8 2 (PropStar 9 13 1 (PropStar 9 11 0 (Dead 2 11) ) ) ) ) ) ) ) ) )
    ) X (PropStar 4 6 2 (PropStar 4 8 0 (PropStar 1 4 1 (PropStar 1 9 2 (DegForce 1 1
    (PropStar 1 13 1 (PropStar 8 13 2 (PropStar 5 13 0 (Dead 6 13) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 1 6 1 (S 2 8 (PropStar 2 8 0
    (PropStar 8 11 1 (Dead 11 14) ) ) (PropStar 2 8 1 (PropStar 8 12 0 (PropStar 8 13 2 (Dead 3 13)
    ) ) ) X ) ) ) ) ) ) ) ) (PropStar 4 13 1 (PropStar 4 10 0 (PropStar 3 4 2 (PropStar 3 11 1
    (S 1 8 X (PropStar 1 8 1 (S 1 9 X (PropStar 1 9 1 (DegClear 1 1 (S 3 7 X (PropStar 3 7 1 (S 2 5
    (PropStar 2 5 0 (PropStar 5 11 2 (PropStar 7 11 0 (PropStar 2 7 2 (PropStar 2 9 1
    (PropStar 7 10 1 (PropStar 7 12 2 (PropStar 9 12 0 (Dead 5 12) ) ) ) ) ) ) ) ) X (PropStar 2 5 2
    (PropStar 2 7 0 (PropStar 7 11 2 (PropStar 5 11 0 (PropStar 2 8 1 (PropStar 5 12 2
    (PropStar 8 12 0 (PropStar 8 13 2 (Dead 3 13) ) ) ) ) ) ) ) ) ) ) (PropStar 3 7 2
    (PropStar 3 9 0 (PropStar 3 8 2 (PropStar 4 8 0 (PropStar 4 9 2 (PropStar 4 6 0 (PropStar 4 7 1
    (PropStar 7 13 0 (PropStar 8 13 1 (PropStar 8 10 2 (PropStar 2 8 0 (PropStar 2 9 1
    (PropStar 9 12 2 (PropStar 6 12 1 (Dead 10 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2
    (DegForce 1 1 (PropStar 1 14 1 (PropStar 3 4 2 (PropStar 3 14 0 (PropStar 6 14 2
    (PropStar 8 14 0 (PropStar 3 8 2 (PropStar 8 13 1 (Dead 10 13) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 1 14 1 (PropStar 3 4 2 (PropStar 3 14 0
    (PropStar 6 14 2 (PropStar 9 14 0 (PropStar 3 9 2 (PropStar 9 13 1 (Dead 10 13) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) X ) ) ) X (PropStar 3 4 2 (S 4 10 (PropStar 4 10 0 (S 1 14 X (PropStar 1 14 1
    (PropStar 3 4 2 (PropStar 3 14 0 (PropStar 6 14 2 (PropStar 4 6 0 (PropStar 3 4 2 (S 8 14
    (PropStar 8 14 0 (PropStar 9 14 1 (PropStar 1 9 2 (PropStar 9 11 0 (Dead 11 12) ) ) ) )
    (PropStar 8 14 1 (PropStar 1 8 2 (PropStar 8 11 0 (Dead 11 12) ) ) ) X ) ) ) ) ) ) ) (S 1 8 X
    (PropStar 1 8 1 (S 4 6 (PropStar 4 6 0 (S 4 5 X (S 1 9 X (PropStar 1 9 1 (DegClear 1 1 (S 3 8
    (PropStar 3 8 0 (PropStar 3 9 2 (PropStar 4 9 0 (PropStar 2 3 1 (PropStar 2 4 2 (S 9 12
    (PropStar 9 12 0 (PropStar 5 12 2 (PropStar 8 12 1 (PropStar 2 8 0 (PropStar 2 7 2
    (PropStar 2 5 0 (PropStar 8 14 2 (PropStar 4 14 1 (Dead 5 14) ) ) ) ) ) ) ) ) (PropStar 9 12 1
    (PropStar 9 10 2 (PropStar 2 9 0 (PropStar 3 10 0 (PropStar 9 14 2 (PropStar 3 14 1
    (PropStar 7 14 0 (PropStar 2 7 2 (Dead 5 7) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) X (PropStar 3 8 2
    (PropStar 4 8 0 (PropStar 4 9 2 (S 8 12 (PropStar 8 12 0 (PropStar 4 12 1 (PropStar 7 12 2
    (PropStar 5 12 0 (PropStar 9 12 1 (PropStar 2 9 0 (PropStar 9 14 2 (Dead 4 14) ) ) ) ) ) ) )
    (PropStar 8 12 1 (PropStar 8 10 2 (PropStar 2 8 0 (PropStar 3 10 0 (PropStar 8 14 2
    (PropStar 2 9 1 (PropStar 3 14 1 (PropStar 5 14 0 (PropStar 3 11 2 (PropStar 4 11 1
    (PropStar 5 7 2 (PropStar 2 7 1 (PropStar 7 13 0 (PropStar 7 12 2 (Dead 3 12) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) X ) ) ) ) ) ) ) (PropStar 1 9 2 (DegForce 1 1 (PropStar 1 13 1 (S 2 9 (PropStar 2 9 0
    (PropStar 9 11 1 (Dead 11 14) ) ) (PropStar 2 9 1 (PropStar 9 12 0 (PropStar 5 12 2
    (PropStar 8 12 1 (PropStar 9 13 2 (PropStar 6 13 0 (PropStar 3 13 2 (Dead 4 13) ) ) ) ) ) ) ) X
    ) ) ) ) ) (PropStar 4 5 2 (PropStar 2 5 0 (PropStar 4 8 0 (S 4 11 X (PropStar 4 11 1
    (PropStar 4 14 2 (PropStar 5 14 1 (PropStar 3 14 0 (PropStar 5 11 2 (PropStar 7 11 0
    (PropStar 8 11 1 (PropStar 3 4 2 (PropStar 4 13 0 (PropStar 8 13 2 (PropStar 6 13 1
    (PropStar 2 6 2 (Dead 6 10) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 11 2 (PropStar 5 11 1
    (PropStar 5 14 2 (PropStar 3 11 0 (PropStar 4 14 1 (PropStar 7 14 0 (PropStar 4 12 0
    (PropStar 8 14 1 (PropStar 8 12 2 (PropStar 6 12 1 (PropStar 2 6 2 (Dead 6 10) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 8 0 (PropStar 1 4 1 (PropStar 1 9 2 (DegForce 1 1
    (PropStar 1 13 1 (S 2 9 (PropStar 2 9 0 (PropStar 9 11 1 (Dead 11 14) ) ) (PropStar 2 9 1
    (PropStar 9 12 0 (PropStar 5 12 2 (PropStar 8 12 1 (PropStar 8 10 2 (PropStar 2 8 0
    (PropStar 8 14 2 (PropStar 9 11 1 (PropStar 4 11 2 (PropStar 9 13 2 (PropStar 6 13 0
    (PropStar 7 13 1 (PropStar 2 7 2 (Dead 7 10) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 1 13 1 (S 2 8 (PropStar 2 8 0
    (PropStar 8 11 1 (Dead 11 14) ) ) (PropStar 2 8 1 (PropStar 8 12 0 (PropStar 8 13 2
    (PropStar 6 13 0 (Dead 5 13) ) ) ) ) X ) ) ) ) ) ) ) ) (PropStar 4 10 1 (PropStar 4 12 0
    (PropStar 3 4 2 (PropStar 3 13 0 (S 4 6 (PropStar 4 6 0 (PropStar 4 5 2 (PropStar 2 5 0
    (PropStar 5 13 0 (PropStar 5 12 2 (PropStar 4 7 1 (PropStar 7 10 2 (S 2 6 X (PropStar 2 6 1
    (PropStar 6 9 2 (PropStar 9 13 1 (PropStar 9 10 0 (PropStar 9 11 2 (PropStar 1 9 1
    (PropStar 2 4 2 (PropStar 4 9 0 (PropStar 4 8 1 (PropStar 1 8 2 (PropStar 6 8 2 (PropStar 9 12 1
    (PropStar 9 14 2 (DegForce 1 1 (PropStar 1 14 1 (PropStar 6 14 0 (PropStar 3 14 2 (Dead 4 14) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 6 2 (PropStar 2 9 1 (PropStar 9 13 2
    (PropStar 6 13 1 (PropStar 6 10 0 (PropStar 6 11 2 (PropStar 1 13 2 (PropStar 1 4 1
    (PropStar 4 9 0 (PropStar 4 8 1 (PropStar 9 12 2 (PropStar 1 8 2 (PropStar 3 9 0
    (PropStar 3 10 2 (PropStar 2 3 1 (PropStar 2 7 0 (PropStar 2 8 1 (PropStar 8 12 0 (Dead 12 13) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 6 13 1
    (PropStar 2 6 0 (PropStar 2 5 2 (PropStar 2 7 1 (PropStar 3 7 2 (PropStar 7 12 0
    (PropStar 6 11 2 (PropStar 4 5 0 (PropStar 4 9 1 (PropStar 9 11 0 (PropStar 1 9 2
    (PropStar 2 9 1 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) (PropStar 5 10 2
    (PropStar 2 5 0 (PropStar 7 10 1 (S 1 9 X (PropStar 1 9 1 (S 4 9 (PropStar 4 9 0 (S 1 8 X
    (PropStar 1 8 1 (PropStar 4 8 2 (PropStar 3 8 0 (PropStar 3 9 2 (PropStar 3 7 1 (PropStar 4 6 0
    (DegClear 1 1 (S 2 7 (PropStar 2 7 0 (PropStar 2 8 1 (S 3 12 (PropStar 3 12 0 (PropStar 8 12 2
    (PropStar 6 12 1 (PropStar 2 6 2 (PropStar 6 10 0 (PropStar 4 10 1 (PropStar 4 12 0
    (PropStar 4 13 2 (Dead 3 13) ) ) ) ) ) ) ) ) X (PropStar 3 12 2 (S 9 12 (PropStar 9 12 0
    (PropStar 4 12 1 (PropStar 4 10 0 (PropStar 5 12 2 (Dead 8 12) ) ) ) ) (PropStar 9 12 1
    (PropStar 2 9 2 (PropStar 9 10 0 (PropStar 4 10 1 (PropStar 4 12 0 (PropStar 4 13 2
    (PropStar 8 13 0 (Dead 3 13) ) ) ) ) ) ) ) X ) ) ) ) ) X (PropStar 2 7 2 (PropStar 2 9 1
    (PropStar 4 7 1 (PropStar 4 10 0 (S 3 12 (PropStar 3 12 0 (PropStar 3 13 2 (PropStar 9 13 0
    (PropStar 4 13 1 (PropStar 4 11 2 (PropStar 3 11 1 (PropStar 5 7 2 (PropStar 7 11 0
    (PropStar 7 12 2 (Dead 9 12) ) ) ) ) ) ) ) ) ) X (PropStar 3 12 2 (PropStar 9 12 0
    (PropStar 9 13 2 (PropStar 7 13 0 (PropStar 6 13 1 (PropStar 6 10 2 (Dead 2 10) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (S 2 8 (PropStar 2 8 0 (PropStar 8 11 1 (PropStar 8 14 2
    (PropStar 1 14 1 (PropStar 6 14 0 (PropStar 3 14 2 (PropStar 4 14 0 (PropStar 4 10 1
    (PropStar 4 6 2 (PropStar 6 13 1 (Dead 2 13) ) ) ) ) ) ) ) ) ) ) (PropStar 2 8 1
    (PropStar 8 12 0 (PropStar 8 13 2 (PropStar 1 13 1 (PropStar 6 13 0 (PropStar 3 13 2
    (PropStar 4 13 0 (PropStar 7 9 2 (Dead 9 13) ) ) ) ) ) ) ) ) X ) ) ) ) X (PropStar 4 9 2
    (PropStar 2 9 1 (PropStar 4 6 0 (PropStar 3 9 0 (PropStar 4 7 1 (PropStar 4 10 0 (S 7 12
    (PropStar 7 12 0 (PropStar 7 13 2 (PropStar 9 13 0 (PropStar 3 13 2 (PropStar 3 7 1
    (PropStar 9 12 2 (PropStar 6 12 1 (PropStar 2 6 2 (Dead 6 10) ) ) ) ) ) ) ) ) X (PropStar 7 12 2
    (PropStar 9 12 0 (PropStar 9 13 2 (PropStar 7 13 0 (PropStar 6 13 1 (PropStar 2 6 2 (Dead 6 10)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2 (PropStar 2 9 1 (PropStar 9 12 0 (PropStar 9 13 2
    (PropStar 7 13 0 (PropStar 6 13 1 (Dead 1 13) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 5 2
    (PropStar 2 3 1 (S 3 8 (PropStar 3 8 0 (S 3 9 X (PropStar 3 9 1 (PropStar 1 9 2 (PropStar 2 9 0
    (PropStar 9 11 1 (PropStar 9 14 2 (PropStar 1 14 1 (PropStar 6 14 0 (PropStar 3 14 2
    (PropStar 4 14 0 (PropStar 4 6 2 (PropStar 2 6 1 (PropStar 6 13 2 (PropStar 4 13 1 (Dead 10 13)
    ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 4 2 (S 4 5 (PropStar 4 5 0 (PropStar 4 6 2 (PropStar 1 4 1
    (PropStar 1 9 2 (S 2 9 (PropStar 2 9 0 (PropStar 9 11 1 (PropStar 9 14 2 (PropStar 1 14 1
    (PropStar 6 14 0 (Dead 3 14) ) ) ) ) ) (PropStar 2 9 1 (PropStar 9 12 0 (PropStar 9 13 2
    (PropStar 3 13 0 (PropStar 6 13 1 (Dead 1 13) ) ) ) ) ) X ) ) ) ) ) (S 4 10 (PropStar 4 10 0
    (S 1 14 X (PropStar 1 14 1 (PropStar 3 4 2 (PropStar 3 14 0 (PropStar 3 13 2 (PropStar 6 14 2
    (PropStar 8 14 1 (PropStar 1 8 2 (PropStar 8 11 0 (Dead 11 12) ) ) ) ) ) ) ) ) (S 1 13 X
    (PropStar 1 13 1 (S 3 13 (PropStar 3 13 0 (PropStar 3 12 2 (PropStar 6 13 2 (PropStar 8 13 1
    (PropStar 1 8 2 (PropStar 8 11 0 (Dead 2 11) ) ) ) ) ) ) X (PropStar 3 13 2 (PropStar 4 13 0
    (S 5 13 (PropStar 5 13 0 (PropStar 9 13 1 (PropStar 1 9 2 (PropStar 9 11 0 (Dead 2 11) ) ) ) )
    (PropStar 5 13 1 (PropStar 5 10 2 (PropStar 2 5 0 (PropStar 5 11 2 (PropStar 7 10 1
    (PropStar 3 10 0 (PropStar 3 11 1 (PropStar 7 11 0 (PropStar 3 14 2 (PropStar 4 14 1 (Dead 5 14)
    ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) (DegForce 1 1 (PropStar 1 4 1 (PropStar 4 9 0 (PropStar 4 8 2
    (PropStar 4 6 0 (S 2 8 (PropStar 2 8 0 (PropStar 2 7 2 (PropStar 7 10 1 (PropStar 2 9 1 (S 3 12
    (PropStar 3 12 0 (PropStar 3 13 2 (PropStar 9 13 0 (PropStar 5 13 1 (Dead 4 13) ) ) ) ) X
    (PropStar 3 12 2 (PropStar 9 12 0 (PropStar 5 12 1 (Dead 4 12) ) ) ) ) ) ) ) ) (PropStar 2 8 1
    (S 3 12 (PropStar 3 12 0 (PropStar 3 13 2 (PropStar 8 12 2 (PropStar 6 12 1 (PropStar 6 10 2
    (PropStar 2 6 0 (PropStar 2 7 2 (PropStar 7 10 1 (PropStar 2 5 1 (PropStar 5 13 0 (Dead 12 13) )
    ) ) ) ) ) ) ) ) ) X (PropStar 3 12 2 (S 4 12 (PropStar 4 12 0 (PropStar 9 12 1 (PropStar 9 10 2
    (PropStar 2 9 0 (PropStar 7 10 1 (PropStar 3 10 0 (PropStar 9 14 2 (PropStar 3 14 1
    (PropStar 7 14 0 (PropStar 3 11 2 (PropStar 4 11 1 (PropStar 4 13 2 (PropStar 8 13 0 (Dead 3 13)
    ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 12 1 (PropStar 5 12 0 (PropStar 9 12 1 (PropStar 9 10 2
    (PropStar 2 9 0 (PropStar 7 10 1 (PropStar 3 10 0 (PropStar 9 14 2 (PropStar 3 14 1
    (PropStar 7 14 0 (PropStar 3 11 2 (PropStar 5 11 1 (Dead 4 11) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) )
    X ) ) ) ) ) ) ) ) ) (PropStar 4 10 1 (PropStar 5 10 2 (PropStar 7 10 1 (PropStar 3 10 0
    (PropStar 8 10 1 (DegClear 10 1 (PropStar 6 10 2 (PropStar 9 10 0 (S 3 11 X (PropStar 3 11 1
    (PropStar 3 14 2 (PropStar 9 14 1 (PropStar 9 11 2 (PropStar 7 11 0 (PropStar 1 9 1
    (PropStar 2 7 2 (PropStar 4 7 0 (PropStar 4 8 2 (Dead 6 8) ) ) ) ) ) ) ) ) ) (PropStar 3 11 2
    (PropStar 9 11 1 (PropStar 9 14 2 (PropStar 3 14 1 (PropStar 7 14 0 (PropStar 2 7 2
    (PropStar 4 7 0 (PropStar 4 8 2 (Dead 6 8) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) X ) ) ) )
    (PropStar 3 8 1 (PropStar 1 8 2 (PropStar 2 8 0 (PropStar 2 7 2 (PropStar 2 9 1 (PropStar 7 10 1
    (PropStar 8 11 1 (PropStar 8 14 2 (PropStar 1 14 1 (PropStar 6 14 0 (PropStar 5 14 1
    (PropStar 3 4 2 (PropStar 4 14 0 (PropStar 4 6 2 (PropStar 4 10 1 (PropStar 2 6 1
    (PropStar 6 13 2 (Dead 4 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) X (PropStar 3 6 2
    (PropStar 4 6 0 (S 3 8 (PropStar 3 8 0 (PropStar 3 9 1 (PropStar 1 9 2 (PropStar 2 9 0
    (PropStar 9 11 1 (PropStar 9 14 2 (PropStar 1 14 1 (PropStar 6 14 0 (PropStar 4 14 2
    (PropStar 3 14 0 (PropStar 3 13 2 (PropStar 6 13 1 (PropStar 6 10 2 (Dead 2 10) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 3 8 1 (PropStar 1 8 2 (PropStar 2 8 0 (PropStar 8 11 1 (PropStar 8 14 2
    (PropStar 1 14 1 (PropStar 6 14 0 (PropStar 4 14 2 (PropStar 3 14 0 (PropStar 3 13 2
    (PropStar 6 13 1 (PropStar 6 10 2 (Dead 2 10) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) )
    (PropStar 2 13 2 (PropStar 1 13 1 (PropStar 4 13 0 (S 3 6 (PropStar 3 6 0 (S 1 14 X
    (PropStar 1 14 1 (PropStar 3 4 2 (PropStar 3 14 0 (PropStar 6 14 2 (PropStar 4 6 0
    (PropStar 6 13 2 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8 (PropStar 2 8 0
    (PropStar 2 9 1 (PropStar 9 12 0 (PropStar 9 11 1 (Dead 11 13) ) ) ) ) (PropStar 2 8 1
    (PropStar 8 12 0 (PropStar 8 11 1 (Dead 11 13) ) ) ) X ) ) ) ) ) ) ) ) ) ) (S 3 13
    (PropStar 3 13 0 (PropStar 6 13 2 (PropStar 3 4 2 (PropStar 4 12 1 (PropStar 3 4 2
    (PropStar 3 14 1 (PropStar 4 10 0 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 4 8 2
    (Dead 3 8) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0 (PropStar 4 9 2
    (Dead 3 9) ) ) ) ) ) ) ) ) ) ) ) ) ) X (S 4 12 X (PropStar 4 12 1 (PropStar 3 4 2
    (PropStar 4 10 0 (S 6 13 (PropStar 6 13 0 (PropStar 4 6 2 (PropStar 6 14 1 (PropStar 6 12 2
    (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 8 13 2 (PropStar 4 9 1 (PropStar 9 12 0
    (PropStar 1 9 2 (PropStar 8 12 1 (PropStar 2 8 0 (PropStar 9 11 1 (PropStar 4 11 2
    (PropStar 6 11 0 (PropStar 3 11 1 (PropStar 9 14 0 (PropStar 3 9 2 (Dead 9 13) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 13 2
    (PropStar 7 13 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 5 13 2 (PropStar 3 5 1
    (PropStar 2 5 0 (PropStar 2 9 1 (PropStar 9 12 0 (PropStar 8 12 1 (Dead 4 12) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) X (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 4 8 2
    (PropStar 4 6 0 (PropStar 9 13 1 (PropStar 1 9 2 (PropStar 9 11 0 (PropStar 9 12 1
    (PropStar 2 9 0 (Dead 9 14) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 13 0 (PropStar 4 9 2 (PropStar 4 6 0 (PropStar 8 13 1 (PropStar 8 11 0
    (PropStar 8 12 1 (PropStar 2 8 0 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 4 2
    (PropStar 3 12 0 (S 4 6 (PropStar 4 6 0 (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 13 0 (PropStar 4 8 2 (PropStar 8 12 1 (PropStar 8 14 2 (PropStar 9 13 1
    (PropStar 1 9 2 (PropStar 9 11 0 (PropStar 2 8 0 (PropStar 2 9 1 (Dead 9 12) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0 (PropStar 4 9 2 (PropStar 9 12 1
    (PropStar 9 14 2 (PropStar 2 9 0 (PropStar 2 8 1 (PropStar 8 12 0 (PropStar 8 11 1 (Dead 11 13)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 6 12 1 (PropStar 2 6 0 (PropStar 6 14 2
    (PropStar 4 14 1 (DegForce 6 1 (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 8 13 2
    (PropStar 3 8 0 (PropStar 4 9 1 (PropStar 9 14 0 (PropStar 1 9 2 (PropStar 2 9 1 (PropStar 3 9 2
    (PropStar 6 13 0 (PropStar 5 13 1 (PropStar 5 10 2 (PropStar 7 10 1 (PropStar 2 3 1
    (PropStar 2 7 2 (Dead 7 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 13 2 (PropStar 3 9 0 (PropStar 6 13 0
    (PropStar 7 13 1 (PropStar 7 10 2 (PropStar 2 7 1 (PropStar 3 7 2 (PropStar 5 10 1
    (PropStar 3 10 0 (PropStar 5 13 2 (PropStar 2 3 1 (Dead 3 5) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 13 2 (PropStar 3 13 0
    (PropStar 3 12 2 (PropStar 4 12 1 (PropStar 4 10 0 (PropStar 3 4 2 (PropStar 3 14 1 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 13 0 (Dead 3 13) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 13 0 (Dead 3 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 14 2
    (PropStar 1 14 1 (PropStar 4 14 0 (PropStar 4 10 1 (PropStar 4 13 2 (S 3 6 (PropStar 3 6 0
    (S 1 13 X (PropStar 1 13 1 (PropStar 3 13 0 (PropStar 6 13 2 (PropStar 4 6 0 (PropStar 6 14 2
    (PropStar 3 4 2 (PropStar 4 12 0 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 2 8
    (PropStar 2 8 0 (PropStar 2 9 1 (PropStar 9 12 0 (PropStar 9 11 1 (Dead 11 13) ) ) ) )
    (PropStar 2 8 1 (PropStar 8 12 0 (PropStar 8 11 1 (Dead 11 13) ) ) ) X ) ) ) ) ) ) ) ) ) ) )
    (S 2 13 (S 6 14 (PropStar 6 14 0 (PropStar 4 6 2 (PropStar 6 13 1 (PropStar 6 10 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 8 14 2 (PropStar 4 9 1 (PropStar 1 9 2
    (PropStar 9 10 0 (PropStar 9 11 1 (PropStar 9 13 0 (PropStar 2 9 1 (Dead 9 12) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 14 2 (PropStar 7 14 1
    (PropStar 3 9 0 (PropStar 4 8 1 (PropStar 8 10 0 (PropStar 8 11 1 (PropStar 8 13 0
    (PropStar 2 8 1 (Dead 8 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 14 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 14 0 (PropStar 4 8 2 (PropStar 9 14 1 (PropStar 1 9 2
    (PropStar 9 11 0 (Dead 11 12) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 14 0 (PropStar 4 9 2 (PropStar 3 9 0 (PropStar 4 6 0 (PropStar 8 14 1
    (PropStar 8 11 0 (Dead 11 12) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 13 1 (PropStar 3 13 0
    (PropStar 3 4 2 (PropStar 4 12 0 (S 4 6 (PropStar 4 6 0 (PropStar 6 14 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 14 0 (PropStar 4 8 2 (PropStar 8 13 1 (PropStar 2 8 0
    (PropStar 8 11 2 (PropStar 9 14 1 (PropStar 1 9 2 (PropStar 9 12 0 (Dead 11 12) ) ) ) ) ) ) ) )
    ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 14 0 (PropStar 4 9 2
    (PropStar 9 13 1 (PropStar 2 9 0 (PropStar 2 8 1 (PropStar 8 12 0 (Dead 12 13) ) ) ) ) ) ) ) ) )
    ) ) ) X (PropStar 4 6 2 (PropStar 6 13 1 (PropStar 2 6 0 (PropStar 6 11 2 (DegForce 6 1 (S 1 8 X
    (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 8 14 2 (PropStar 4 9 1 (PropStar 9 11 0
    (PropStar 1 9 2 (PropStar 2 9 1 (Dead 9 12) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 3 9 0
    (PropStar 4 8 1 (PropStar 8 11 0 (PropStar 2 8 1 (Dead 8 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) X ) ) ) X (PropStar 3 6 2 (PropStar 4 6 0 (PropStar 6 14 2 (PropStar 3 14 0
    (PropStar 3 13 1 (PropStar 3 6 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 14 0 (Dead 3 14) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 14 0 (Dead 3 14) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 1 6 2 (PropStar 1 3 1 (PropStar 1 4 1 (S 3 8
    (PropStar 3 8 0 (PropStar 3 9 2 (PropStar 4 9 0 (PropStar 4 8 2 (PropStar 2 3 1 (S 2 6
    (PropStar 2 6 0 (PropStar 2 7 2 (PropStar 2 3 1 (S 1 11 X (PropStar 1 11 1 (PropStar 1 2 2
    (PropStar 1 6 2 (DegClear 1 1 (PropStar 1 12 2 (S 2 12 (PropStar 2 12 0 (PropStar 2 13 1
    (PropStar 2 11 2 (PropStar 4 11 0 (PropStar 6 12 1 (PropStar 6 14 0 (PropStar 2 14 1
    (PropStar 5 14 2 (PropStar 6 9 2 (PropStar 7 14 1 (PropStar 7 11 0 (PropStar 6 11 1 (Dead 11 13)
    ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 12 1 (PropStar 2 14 0 (PropStar 2 13 1 (PropStar 2 10 2
    (PropStar 7 10 1 (PropStar 6 14 1 (PropStar 6 12 0 (PropStar 5 12 2 (Dead 7 12) ) ) ) ) ) ) ) )
    X ) ) ) ) ) ) (PropStar 1 11 2 (S 7 10 X (PropStar 7 10 1 (S 6 11 (PropStar 6 11 0
    (PropStar 2 11 1 (PropStar 5 11 2 (PropStar 7 11 1 (S 1 13 X (PropStar 1 13 1 (DegClear 1 1
    (PropStar 1 2 2 (PropStar 2 14 0 (PropStar 1 6 2 (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) )
    (PropStar 1 13 2 (PropStar 2 13 0 (PropStar 2 14 2 (PropStar 1 14 1 (PropStar 4 14 0
    (PropStar 7 14 0 (PropStar 1 12 2 (PropStar 2 12 1 (PropStar 4 7 1 (PropStar 4 10 2
    (PropStar 3 10 0 (PropStar 3 9 2 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 6 11 1
    (S 1 13 X (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 2 2 (PropStar 1 6 2 (PropStar 6 14 0
    (PropStar 2 14 1 (PropStar 2 12 0 (Dead 11 12) ) ) ) ) ) ) ) (PropStar 1 13 2 (PropStar 6 13 0
    (PropStar 2 13 1 (PropStar 5 13 2 (Dead 7 13) ) ) ) ) ) ) X ) ) (PropStar 7 10 2
    (PropStar 5 10 1 (PropStar 2 10 0 (PropStar 2 11 1 (PropStar 2 14 2 (PropStar 1 14 1
    (PropStar 4 14 0 (PropStar 1 12 2 (PropStar 4 10 2 (PropStar 9 14 2 (PropStar 3 14 0
    (PropStar 3 10 1 (PropStar 3 13 2 (PropStar 4 13 1 (PropStar 1 13 2 (PropStar 2 13 0
    (PropStar 6 13 1 (PropStar 6 11 0 (PropStar 4 6 0 (PropStar 4 11 2 (PropStar 3 11 0
    (PropStar 3 12 2 (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) (PropStar 2 3 1 (PropStar 3 6 0 (S 1 11 X (PropStar 1 11 1 (PropStar 1 2 2
    (PropStar 1 6 2 (DegClear 1 1 (PropStar 1 12 2 (S 2 12 (PropStar 2 12 0 (PropStar 2 13 1
    (PropStar 6 13 0 (PropStar 6 14 1 (Dead 12 14) ) ) ) ) (PropStar 2 12 1 (PropStar 6 12 0
    (PropStar 6 13 1 (PropStar 2 14 0 (Dead 13 14) ) ) ) ) X ) ) ) ) ) ) (PropStar 1 11 2 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 14 2 (DegClear 1 1 (PropStar 1 13 2 (S 2 13 (PropStar 2 13 0
    (PropStar 2 14 1 (PropStar 6 14 0 (PropStar 3 14 2 (PropStar 6 13 1 (PropStar 6 11 0
    (PropStar 6 10 2 (PropStar 2 4 2 (PropStar 4 12 0 (PropStar 9 12 2 (PropStar 3 12 0
    (PropStar 2 11 0 (PropStar 5 8 2 (DegClear 6 0 (PropStar 4 6 1 (PropStar 4 13 2 (PropStar 3 13 1
    (PropStar 3 11 2 (PropStar 4 11 1 (PropStar 5 11 2 (PropStar 3 5 1 (PropStar 4 14 0
    (PropStar 7 11 1 (PropStar 9 14 1 (PropStar 2 9 0 (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) (PropStar 2 13 1 (PropStar 6 13 0 (PropStar 6 14 1 (PropStar 6 11 0
    (PropStar 2 11 0 (PropStar 3 13 2 (PropStar 6 12 2 (PropStar 8 12 0 (Dead 9 12) ) ) ) ) ) ) ) )
    X ) ) ) ) ) (PropStar 1 12 2 (S 2 11 (PropStar 2 11 0 (PropStar 2 12 1 (PropStar 6 12 0
    (PropStar 3 12 2 (PropStar 6 11 1 (PropStar 6 13 2 (PropStar 1 13 1 (PropStar 8 13 0 (Dead 9 13)
    ) ) ) ) ) ) ) ) (PropStar 2 11 1 (PropStar 6 11 0 (PropStar 6 12 1 (PropStar 3 11 2
    (PropStar 6 10 2 (PropStar 2 12 0 (PropStar 2 13 2 (PropStar 1 13 1 (PropStar 4 13 0
    (PropStar 9 13 2 (PropStar 3 13 0 (PropStar 5 8 2 (DegClear 1 1 (PropStar 1 14 2
    (PropStar 6 14 0 (PropStar 2 14 0 (DegClear 6 0 (PropStar 4 6 1 (PropStar 4 12 2
    (PropStar 3 12 1 (PropStar 3 14 2 (PropStar 4 14 1 (PropStar 5 14 2 (PropStar 3 5 1
    (PropStar 4 11 0 (PropStar 7 14 1 (PropStar 9 11 1 (PropStar 2 9 0 (Dead 9 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) X ) ) ) ) ) ) X (PropStar 3 8 2
    (PropStar 4 8 0 (PropStar 4 9 2 (PropStar 3 9 0 (PropStar 2 3 1 (S 2 6 (PropStar 2 6 0
    (PropStar 2 5 2 (PropStar 2 3 1 (S 1 11 X (PropStar 1 11 1 (PropStar 1 2 2 (PropStar 1 6 2
    (DegClear 1 1 (PropStar 1 12 2 (S 2 12 (PropStar 2 12 0 (PropStar 2 13 1 (PropStar 2 11 2
    (PropStar 4 11 0 (PropStar 6 12 1 (PropStar 6 14 0 (PropStar 2 14 1 (PropStar 6 8 2
    (PropStar 7 14 2 (PropStar 5 14 1 (PropStar 5 11 0 (PropStar 5 12 2 (PropStar 6 11 1
    (Dead 11 13) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 12 1 (PropStar 2 14 0 (PropStar 2 13 1
    (PropStar 2 10 2 (PropStar 5 10 1 (PropStar 6 14 1 (PropStar 6 12 0 (PropStar 5 12 2 (Dead 7 12)
    ) ) ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 1 11 2 (S 5 10 X (PropStar 5 10 1 (S 6 11
    (PropStar 6 11 0 (PropStar 2 11 1 (PropStar 7 11 2 (PropStar 5 11 1 (S 1 13 X (PropStar 1 13 1
    (DegClear 1 1 (PropStar 1 2 2 (PropStar 2 14 0 (PropStar 1 6 2 (PropStar 6 12 1 (Dead 12 14) ) )
    ) ) ) ) (PropStar 1 13 2 (PropStar 2 13 0 (PropStar 2 14 2 (PropStar 1 14 1 (PropStar 4 14 0
    (PropStar 5 14 0 (PropStar 1 12 2 (PropStar 2 12 1 (PropStar 4 5 1 (PropStar 4 10 2
    (PropStar 3 10 0 (PropStar 3 8 2 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 6 11 1
    (S 1 13 X (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 2 2 (PropStar 1 6 2 (PropStar 6 14 0
    (PropStar 2 14 1 (PropStar 2 12 0 (Dead 11 12) ) ) ) ) ) ) ) (PropStar 1 13 2 (PropStar 6 13 0
    (PropStar 2 13 1 (PropStar 5 13 2 (Dead 7 13) ) ) ) ) ) ) X ) ) (PropStar 5 10 2
    (PropStar 7 10 1 (PropStar 2 10 0 (PropStar 2 11 1 (PropStar 2 14 2 (PropStar 1 14 1
    (PropStar 4 14 0 (PropStar 1 12 2 (PropStar 4 10 2 (PropStar 8 14 2 (PropStar 3 14 0
    (PropStar 3 10 1 (PropStar 3 13 2 (PropStar 4 13 1 (PropStar 1 13 2 (PropStar 2 13 0
    (PropStar 6 13 1 (PropStar 6 11 0 (PropStar 4 6 0 (PropStar 4 11 2 (PropStar 3 11 0
    (PropStar 3 12 2 (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) (PropStar 2 3 1 (PropStar 3 6 0 (S 1 11 X (PropStar 1 11 1 (PropStar 1 2 2
    (PropStar 1 6 2 (DegClear 1 1 (PropStar 1 12 2 (S 2 12 (PropStar 2 12 0 (PropStar 2 13 1
    (PropStar 6 13 0 (PropStar 6 14 1 (Dead 12 14) ) ) ) ) (PropStar 2 12 1 (PropStar 6 12 0
    (PropStar 6 13 1 (PropStar 2 14 0 (Dead 13 14) ) ) ) ) X ) ) ) ) ) ) (PropStar 1 11 2 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 14 2 (DegClear 1 1 (PropStar 1 13 2 (S 2 13 (PropStar 2 13 0
    (PropStar 2 14 1 (PropStar 6 14 0 (PropStar 3 14 2 (PropStar 6 13 1 (PropStar 6 11 0
    (PropStar 6 10 2 (PropStar 2 4 2 (PropStar 4 12 0 (PropStar 8 12 2 (PropStar 3 12 0
    (PropStar 2 11 0 (PropStar 7 9 2 (DegClear 6 0 (PropStar 4 6 1 (PropStar 4 13 2 (PropStar 3 13 1
    (PropStar 3 11 2 (PropStar 4 11 1 (PropStar 7 11 2 (PropStar 3 7 1 (PropStar 4 14 0
    (PropStar 5 11 1 (PropStar 8 14 1 (PropStar 2 8 0 (Dead 8 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) (PropStar 2 13 1 (PropStar 6 13 0 (PropStar 6 14 1 (PropStar 6 11 0
    (PropStar 2 11 0 (PropStar 3 13 2 (PropStar 6 12 2 (PropStar 8 12 0 (Dead 9 12) ) ) ) ) ) ) ) )
    X ) ) ) ) ) (PropStar 1 12 2 (S 2 11 (PropStar 2 11 0 (PropStar 2 12 1 (PropStar 6 12 0
    (PropStar 3 12 2 (PropStar 6 11 1 (PropStar 6 13 2 (PropStar 1 13 1 (PropStar 8 13 0 (Dead 9 13)
    ) ) ) ) ) ) ) ) (PropStar 2 11 1 (PropStar 6 11 0 (PropStar 6 12 1 (PropStar 3 11 2
    (PropStar 6 10 2 (PropStar 2 12 0 (PropStar 2 13 2 (PropStar 1 13 1 (PropStar 4 13 0
    (PropStar 8 13 2 (PropStar 3 13 0 (PropStar 7 9 2 (DegClear 1 1 (PropStar 1 14 2
    (PropStar 6 14 0 (PropStar 2 14 0 (DegClear 6 0 (PropStar 4 6 1 (PropStar 4 12 2
    (PropStar 3 12 1 (PropStar 3 14 2 (PropStar 4 14 1 (PropStar 7 14 2 (PropStar 3 7 1
    (PropStar 4 11 0 (PropStar 5 14 1 (PropStar 8 11 1 (PropStar 2 8 0 (Dead 8 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) (S 1 4 X
    (S 1 6 X (PropStar 1 4 1 (S 1 11 X (PropStar 1 11 1 (PropStar 1 3 2 (S 3 13 (PropStar 3 13 0
    (PropStar 3 14 1 (PropStar 1 3 2 (PropStar 1 12 1 (S 1 2 X (PropStar 1 2 1 (DegClear 1 1
    (PropStar 1 8 2 (PropStar 1 9 2 (S 8 13 (PropStar 8 13 0 (PropStar 8 14 1 (Dead 3 14) ) )
    (PropStar 8 13 1 (S 6 11 (PropStar 6 11 0 (PropStar 6 12 2 (S 2 6 (PropStar 2 6 0
    (PropStar 2 4 2 (PropStar 4 11 0 (PropStar 4 6 2 (Dead 6 12) ) ) ) ) X (PropStar 2 6 2
    (PropStar 4 6 0 (PropStar 2 12 0 (PropStar 2 4 2 (Dead 4 11) ) ) ) ) ) ) ) X (PropStar 6 11 2
    (PropStar 8 11 0 (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 9 11 1 (PropStar 9 13 0
    (Dead 13 14) ) ) ) ) ) ) ) ) X ) ) ) ) ) (PropStar 1 2 2 (PropStar 2 14 0 (PropStar 2 13 1
    (PropStar 2 4 2 (S 4 11 (PropStar 4 11 0 (PropStar 4 12 2 (PropStar 3 4 1 (PropStar 4 10 1
    (S 6 11 (PropStar 6 11 0 (PropStar 4 6 2 (Dead 6 12) ) ) X (PropStar 6 11 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 11 0 (PropStar 4 8 2 (Dead 8 12) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 9 11 0 (PropStar 4 9 2 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 2 4 2 (PropStar 2 11 0 (S 4 6 (PropStar 4 6 0 (S 6 12 (PropStar 6 12 0
    (PropStar 4 12 2 (PropStar 6 11 2 (PropStar 3 4 1 (S 1 8 X (PropStar 1 8 1 (PropStar 8 11 0
    (PropStar 8 12 2 (PropStar 5 12 1 (PropStar 5 10 2 (PropStar 2 5 0 (PropStar 9 11 1
    (PropStar 1 9 2 (PropStar 9 13 0 (Dead 13 14) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 9 11 0 (PropStar 9 12 2 (PropStar 7 12 1 (PropStar 7 10 2
    (PropStar 2 7 0 (PropStar 2 8 1 (PropStar 8 13 0 (Dead 3 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 8 11 2 (PropStar 6 11 0
    (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 2 9 1 (Dead 9 13) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 9 11 2 (PropStar 6 11 0
    (PropStar 4 9 0 (PropStar 4 12 2 (PropStar 8 12 1 (PropStar 8 14 0 (Dead 2 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) X (PropStar 4 6 2 (PropStar 6 11 0 (PropStar 6 12 2 (PropStar 2 6 1 (PropStar 3 6 0
    (PropStar 6 13 2 (PropStar 3 11 2 (PropStar 3 4 1 (PropStar 4 12 0 (PropStar 4 13 1
    (PropStar 4 10 0 (PropStar 4 6 2 (DegClear 6 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0
    (Dead 4 12) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (Dead 4 12) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 13 1 (S 1 2 X
    (PropStar 1 2 1 (S 1 8 X (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (PropStar 1 3 2 (S 9 13
    (PropStar 9 13 0 (PropStar 9 12 1 (Dead 12 14) ) ) (PropStar 9 13 1 (PropStar 3 9 0 (S 9 11
    (PropStar 9 11 0 (PropStar 8 11 2 (PropStar 6 11 0 (PropStar 5 11 1 (PropStar 9 10 2
    (PropStar 6 10 1 (PropStar 7 10 1 (PropStar 3 8 1 (PropStar 6 8 2 (PropStar 9 12 1
    (PropStar 9 14 0 (PropStar 3 14 1 (PropStar 5 14 2 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 9 11 2 (PropStar 6 11 0 (PropStar 7 11 1 (S 6 10 X (PropStar 6 10 1 (PropStar 6 8 2
    (S 2 6 (PropStar 2 6 0 (PropStar 2 11 2 (PropStar 4 11 0 (PropStar 4 6 2 (PropStar 4 8 0
    (PropStar 4 12 1 (PropStar 9 12 0 (PropStar 3 12 1 (PropStar 3 8 2 (PropStar 3 5 1
    (PropStar 2 5 2 (PropStar 2 12 0 (PropStar 2 4 2 (PropStar 3 11 0 (PropStar 3 10 2 (Dead 4 10) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 6 2 (PropStar 4 6 0 (PropStar 2 8 0 (PropStar 4 11 2
    (PropStar 2 11 0 (PropStar 2 12 1 (PropStar 9 12 0 (Dead 3 12) ) ) ) ) ) ) ) ) ) )
    (PropStar 6 10 2 (PropStar 9 10 0 (PropStar 8 10 1 (PropStar 3 10 2 (PropStar 9 14 1
    (PropStar 9 12 0 (PropStar 3 12 1 (PropStar 8 12 2 (PropStar 5 12 1 (PropStar 3 5 2 (Dead 5 10)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) (PropStar 1 8 2 (S 8 13 (PropStar 8 13 0
    (PropStar 8 14 1 (PropStar 8 12 2 (PropStar 1 12 1 (PropStar 6 12 0 (PropStar 5 12 1
    (PropStar 5 10 2 (PropStar 6 11 2 (PropStar 8 11 0 (PropStar 9 11 1 (PropStar 1 9 2 (Dead 9 13)
    ) ) ) ) ) ) ) ) ) ) ) (PropStar 8 13 1 (PropStar 3 8 0 (S 1 9 X (PropStar 1 9 1 (DegClear 1 1
    (PropStar 1 12 2 (S 8 11 (PropStar 8 11 0 (PropStar 9 11 2 (PropStar 6 11 0 (PropStar 7 11 1
    (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 6 10 1 (PropStar 3 9 1 (PropStar 6 9 2
    (PropStar 8 12 1 (PropStar 8 14 0 (PropStar 3 14 1 (PropStar 7 14 2 (Dead 9 14) ) ) ) ) ) ) ) )
    ) ) ) ) ) X (PropStar 8 11 2 (PropStar 6 11 0 (PropStar 5 11 1 (S 6 10 X (PropStar 6 10 1
    (PropStar 6 9 2 (S 2 6 (PropStar 2 6 0 (PropStar 2 11 2 (PropStar 4 11 0 (PropStar 4 6 2
    (PropStar 4 9 0 (PropStar 4 12 1 (PropStar 8 12 0 (PropStar 3 12 1 (PropStar 3 9 2
    (PropStar 3 7 1 (PropStar 2 7 2 (PropStar 2 12 0 (PropStar 2 4 2 (PropStar 3 11 0
    (PropStar 3 10 2 (Dead 4 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 6 2 (PropStar 4 6 0
    (PropStar 2 9 0 (PropStar 4 11 2 (PropStar 2 11 0 (PropStar 2 12 1 (PropStar 8 12 0 (Dead 3 12)
    ) ) ) ) ) ) ) ) ) ) (PropStar 6 10 2 (PropStar 8 10 0 (PropStar 9 10 1 (PropStar 3 10 2
    (PropStar 8 14 1 (PropStar 8 12 0 (PropStar 3 12 1 (PropStar 9 12 2 (PropStar 7 12 1
    (PropStar 3 7 2 (Dead 7 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2 (PropStar 3 9 1
    (PropStar 9 13 0 (PropStar 9 14 1 (PropStar 9 12 2 (PropStar 1 12 1 (PropStar 6 12 0
    (PropStar 3 14 0 (PropStar 6 11 2 (PropStar 8 11 0 (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) )
    ) (PropStar 1 2 2 (PropStar 2 13 0 (PropStar 2 14 1 (PropStar 2 12 2 (PropStar 1 12 1
    (PropStar 4 12 0 (PropStar 2 4 2 (PropStar 2 11 0 (PropStar 3 14 0 (S 6 12 (PropStar 6 12 0
    (PropStar 4 6 2 (Dead 6 11) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0
    (PropStar 4 8 2 (Dead 8 11) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0
    (PropStar 4 9 2 (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) (PropStar 1 3 2
    (S 1 12 X (PropStar 1 12 1 (PropStar 1 3 2 (S 3 11 (PropStar 3 11 0 (S 3 12 X (PropStar 3 12 1
    (PropStar 3 14 0 (S 1 13 X (PropStar 1 13 1 (S 4 12 (PropStar 4 12 0 (PropStar 2 4 2 (S 2 12
    (PropStar 2 12 0 (PropStar 2 13 1 (PropStar 1 2 2 (Dead 2 11) ) ) ) X (S 6 12 (PropStar 6 12 0
    (PropStar 4 6 2 (Dead 6 13) ) ) X (PropStar 6 12 2 (S 8 12 (PropStar 8 12 0 (PropStar 9 12 1
    (PropStar 1 9 2 (PropStar 9 14 0 (Dead 3 14) ) ) ) ) (PropStar 8 12 1 (PropStar 1 8 2
    (PropStar 8 14 0 (Dead 3 14) ) ) ) X ) ) ) ) ) ) X (PropStar 2 4 2 (PropStar 2 12 0 (S 2 13 X
    (PropStar 2 13 1 (PropStar 1 2 2 (Dead 2 11) ) ) (PropStar 2 4 2 (PropStar 4 13 0 (S 6 13
    (PropStar 6 13 0 (PropStar 4 6 2 (Dead 6 12) ) ) X (PropStar 6 13 2 (S 8 13 (PropStar 8 13 0
    (PropStar 9 13 1 (PropStar 1 9 2 (PropStar 9 11 0 (PropStar 3 9 1 (PropStar 9 12 2
    (PropStar 6 12 0 (PropStar 7 12 1 (PropStar 7 10 2 (Dead 9 10) ) ) ) ) ) ) ) ) )
    (PropStar 8 13 1 (PropStar 1 8 2 (PropStar 8 11 0 (PropStar 3 8 1 (PropStar 8 12 2
    (PropStar 6 12 0 (PropStar 5 12 1 (PropStar 5 10 2 (Dead 8 10) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) )
    ) ) (PropStar 1 3 2 (PropStar 2 3 1 (S 1 2 X (PropStar 1 2 1 (S 1 8 X (PropStar 1 8 1
    (DegClear 1 1 (PropStar 1 9 2 (S 3 9 (PropStar 3 9 0 (PropStar 9 11 1 (Dead 11 14) ) )
    (PropStar 3 9 1 (PropStar 9 13 0 (PropStar 9 12 2 (PropStar 6 12 0 (PropStar 7 12 1
    (PropStar 7 10 2 (PropStar 3 7 0 (PropStar 5 10 1 (PropStar 5 7 2 (PropStar 5 8 2
    (PropStar 8 13 1 (PropStar 3 8 2 (PropStar 8 10 0 (PropStar 8 11 2 (PropStar 6 11 1
    (PropStar 9 14 1 (PropStar 5 9 0 (PropStar 5 11 1 (PropStar 5 14 0 (DegOver5 3 1) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 3 8
    (PropStar 3 8 0 (PropStar 8 11 1 (Dead 11 14) ) ) (PropStar 3 8 1 (PropStar 8 13 0
    (PropStar 8 12 2 (PropStar 6 12 0 (PropStar 5 12 1 (PropStar 5 10 2 (PropStar 3 5 0
    (PropStar 7 10 1 (PropStar 5 7 2 (PropStar 7 9 2 (PropStar 9 13 1 (PropStar 3 9 2
    (PropStar 9 10 0 (PropStar 9 11 2 (PropStar 6 11 1 (PropStar 8 14 1 (PropStar 7 8 0
    (PropStar 7 11 1 (PropStar 7 14 0 (DegOver5 3 1) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) )
    ) ) (PropStar 1 2 2 (PropStar 2 13 0 (PropStar 2 4 2 (PropStar 4 12 0 (PropStar 2 14 1
    (PropStar 2 11 0 (DegForce 1 1 (PropStar 1 4 1 (PropStar 1 12 1 (S 4 6 (PropStar 4 6 0
    (PropStar 6 12 2 (PropStar 8 12 0 (Dead 9 12) ) ) ) X (PropStar 4 6 2 (PropStar 4 8 0 (Dead 8 9)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (S 3 4 X (S 5 10 X (PropStar 5 10 1 (S 5 12 (PropStar 5 12 0
    (PropStar 6 12 2 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 5 13 2
    (PropStar 9 10 2 (PropStar 7 10 1 (PropStar 7 13 0 (PropStar 8 13 1 (PropStar 3 12 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 1 13 2 (PropStar 8 12 0 (PropStar 8 11 2 (PropStar 5 11 1
    (PropStar 5 14 2 (PropStar 7 14 1 (PropStar 9 13 1 (PropStar 3 11 0 (PropStar 3 9 1
    (PropStar 3 13 0 (PropStar 3 7 1 (Dead 7 14) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (PropStar 8 11 0 (PropStar 3 8 1 (PropStar 3 14 0 (PropStar 3 9 1 (PropStar 3 13 2
    (PropStar 1 13 1 (PropStar 8 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 5 12 2 (S 7 10 X (PropStar 7 10 1 (PropStar 7 12 0 (PropStar 8 12 1 (PropStar 1 8 2
    (PropStar 8 14 0 (PropStar 6 12 2 (PropStar 7 13 2 (PropStar 5 13 0 (PropStar 9 13 1
    (PropStar 6 8 2 (S 1 9 X (PropStar 1 9 1 (PropStar 1 13 2 (PropStar 8 13 1 (PropStar 8 11 0
    (PropStar 3 8 1 (PropStar 3 13 0 (PropStar 3 5 1 (PropStar 3 14 1 (PropStar 9 11 2
    (PropStar 5 7 2 (PropStar 7 14 1 (Dead 11 14) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 9 2
    (PropStar 9 11 0 (PropStar 3 9 1 (PropStar 3 14 0 (PropStar 3 8 1 (PropStar 3 13 2
    (PropStar 1 13 1 (PropStar 9 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 7 9 2 (S 7 12 (PropStar 7 12 0 (PropStar 8 12 1 (PropStar 1 8 2 (PropStar 8 14 0
    (PropStar 6 12 2 (PropStar 6 8 2 (S 9 14 X (PropStar 9 14 1 (PropStar 9 12 0 (PropStar 9 11 2
    (PropStar 7 11 1 (PropStar 5 7 2 (PropStar 5 13 0 (PropStar 1 4 1 (PropStar 5 14 1
    (PropStar 7 9 2 (PropStar 9 13 1 (PropStar 1 13 2 (PropStar 8 13 1 (PropStar 3 11 0
    (PropStar 3 8 1 (PropStar 3 13 0 (PropStar 3 5 1 (Dead 5 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 9 14 2 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 7 14 1 (PropStar 7 11 2
    (PropStar 9 11 1 (PropStar 9 13 2 (S 1 2 X (PropStar 1 2 1 (DegClear 1 1 (PropStar 1 13 2
    (PropStar 8 13 1 (PropStar 3 11 0 (PropStar 3 8 1 (PropStar 3 13 0 (PropStar 3 14 1 (S 2 8
    (PropStar 2 8 0 (PropStar 2 9 2 (Dead 9 14) ) ) X (PropStar 2 8 2 (PropStar 4 8 0
    (PropStar 4 9 2 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 2 2 (DegForce 1 1
    (PropStar 1 13 1 (PropStar 6 13 0 (PropStar 5 8 2 (PropStar 6 14 1 (PropStar 8 13 1
    (PropStar 3 11 0 (PropStar 3 8 1 (PropStar 2 8 0 (PropStar 2 14 1 (Dead 11 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 7 12 1 (S 8 12 (PropStar 8 12 0 (S 9 12 X
    (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (Dead 10 14) ) ) ) (PropStar 9 12 2
    (PropStar 6 12 0 (S 1 8 X (PropStar 1 4 1 (S 4 6 (PropStar 4 6 0 (PropStar 4 12 2
    (PropStar 4 5 1 (PropStar 3 5 0 (PropStar 3 9 1 (PropStar 4 9 0 (PropStar 2 4 2 (S 6 11 X
    (PropStar 6 11 1 (PropStar 6 13 2 (PropStar 8 13 1 (PropStar 8 11 2 (PropStar 5 11 1
    (PropStar 4 11 0 (PropStar 4 10 2 (PropStar 8 10 0 (PropStar 9 10 1 (PropStar 9 13 0
    (PropStar 1 3 2 (PropStar 3 4 1 (PropStar 3 10 2 (PropStar 3 7 0 (PropStar 5 7 2 (S 2 8
    (PropStar 2 8 0 (PropStar 2 12 1 (Dead 10 12) ) ) (PropStar 2 8 1 (PropStar 1 2 2
    (PropStar 2 13 0 (PropStar 2 14 1 (Dead 12 14) ) ) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 6 11 2 (PropStar 8 11 1 (PropStar 8 13 2 (PropStar 5 13 0 (PropStar 6 13 1
    (PropStar 1 3 2 (PropStar 3 13 1 (PropStar 3 6 2 (PropStar 6 10 0 (PropStar 4 10 2
    (PropStar 9 13 2 (PropStar 3 4 1 (PropStar 3 10 2 (PropStar 3 7 0 (PropStar 2 3 1
    (PropStar 2 8 0 (PropStar 2 12 1 (PropStar 2 9 2 (Dead 7 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 8 0 (PropStar 4 9 1 (PropStar 3 9 0
    (PropStar 3 5 1 (PropStar 1 9 2 (PropStar 9 11 1 (PropStar 9 14 0 (PropStar 3 14 1
    (PropStar 9 13 2 (PropStar 1 13 1 (Dead 6 13) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (PropStar 8 11 1 (PropStar 8 13 2 (PropStar 6 13 1 (Dead 1 13) ) ) ) ) ) ) ) ) )
    (PropStar 8 12 1 (PropStar 1 8 2 (PropStar 8 14 0 (PropStar 7 14 2 (PropStar 9 14 1
    (PropStar 6 8 2 (DegClear 12 1 (S 8 11 (PropStar 8 11 0 (PropStar 9 11 2 (PropStar 3 8 1
    (PropStar 1 4 1 (PropStar 7 11 1 (DegForce 8 1 (PropStar 3 8 1 (S 4 9 (PropStar 4 9 0
    (PropStar 4 8 2 (PropStar 2 8 0 (PropStar 4 5 1 (PropStar 4 10 0 (PropStar 3 5 0
    (PropStar 10 13 1 (PropStar 4 6 0 (DegClear 10 1 (PropStar 3 10 2 (S 1 2 X (PropStar 1 2 1
    (PropStar 2 9 2 (PropStar 2 11 1 (Dead 7 11) ) ) ) (PropStar 1 2 2 (PropStar 2 11 1 (Dead 11 14)
    ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 9 2 (PropStar 4 6 0 (PropStar 4 7 1 (PropStar 4 11 0
    (PropStar 4 8 2 (PropStar 2 8 0 (PropStar 4 10 1 (Dead 5 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 8 11 1 (PropStar 8 13 2 (PropStar 5 13 0 (PropStar 6 13 1 (Dead 1 13) ) ) ) ) X ) ) )
    ) ) ) ) ) X ) ) X ) ) ) ) ) ) (PropStar 5 10 2 (PropStar 7 10 1 (S 7 12 (PropStar 7 12 0
    (PropStar 6 12 2 (PropStar 8 12 1 (PropStar 1 8 2 (PropStar 8 14 0 (Dead 10 14) ) ) ) ) ) X
    (PropStar 7 12 2 (S 5 12 (PropStar 5 12 0 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0
    (PropStar 6 12 2 (PropStar 6 9 2 (S 8 14 X (PropStar 8 14 1 (PropStar 8 12 0 (PropStar 8 11 2
    (PropStar 5 11 1 (PropStar 5 7 2 (PropStar 7 13 0 (PropStar 1 4 1 (PropStar 5 8 2
    (PropStar 8 13 1 (PropStar 1 13 2 (PropStar 7 14 1 (PropStar 9 13 1 (PropStar 3 11 0
    (PropStar 3 9 1 (PropStar 3 13 0 (PropStar 3 7 1 (Dead 7 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 8 14 2 (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 5 14 1 (PropStar 5 11 2
    (PropStar 8 11 1 (PropStar 8 13 2 (S 1 2 X (PropStar 1 2 1 (DegClear 1 1 (PropStar 1 13 2
    (PropStar 9 13 1 (PropStar 3 11 0 (PropStar 3 9 1 (PropStar 3 13 0 (PropStar 3 14 1 (S 2 8
    (PropStar 2 8 0 (PropStar 2 9 2 (PropStar 4 9 0 (PropStar 4 8 2 (Dead 8 14) ) ) ) ) X
    (PropStar 2 8 2 (PropStar 2 14 0 (PropStar 2 9 2 (PropStar 4 9 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) )
    ) ) ) (PropStar 1 2 2 (DegForce 1 1 (PropStar 1 13 1 (PropStar 6 13 0 (PropStar 6 14 1
    (PropStar 7 9 2 (PropStar 9 13 1 (PropStar 3 11 0 (PropStar 3 9 1 (PropStar 2 9 0
    (PropStar 2 14 1 (Dead 11 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 5 12 1 (S 9 12 (PropStar 9 12 0 (S 8 12 X (PropStar 8 12 1 (PropStar 1 8 2
    (PropStar 8 14 0 (Dead 10 14) ) ) ) (PropStar 8 12 2 (PropStar 6 12 0 (S 1 9 X (PropStar 1 4 1
    (S 4 6 (PropStar 4 6 0 (PropStar 4 12 2 (PropStar 4 7 1 (PropStar 3 7 0 (PropStar 3 8 1
    (PropStar 4 8 0 (PropStar 2 4 2 (S 6 11 X (PropStar 6 11 1 (PropStar 6 13 2 (PropStar 9 13 1
    (PropStar 9 11 2 (PropStar 7 11 1 (PropStar 4 11 0 (PropStar 4 10 2 (PropStar 9 10 0
    (PropStar 8 10 1 (PropStar 8 13 0 (PropStar 1 3 2 (PropStar 3 4 1 (PropStar 3 10 2
    (PropStar 3 5 0 (PropStar 5 7 2 (S 2 9 (PropStar 2 9 0 (PropStar 2 12 1 (Dead 10 12) ) )
    (PropStar 2 9 1 (PropStar 1 2 2 (PropStar 2 13 0 (PropStar 2 14 1 (Dead 12 14) ) ) ) ) X ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 6 11 2 (PropStar 9 11 1 (PropStar 9 13 2 (PropStar 7 13 0
    (PropStar 6 13 1 (PropStar 1 3 2 (PropStar 3 13 1 (PropStar 3 6 2 (PropStar 6 10 0
    (PropStar 4 10 2 (PropStar 8 13 2 (PropStar 3 4 1 (PropStar 3 10 2 (PropStar 3 5 0
    (PropStar 2 3 1 (PropStar 2 9 0 (PropStar 2 12 1 (PropStar 2 8 2 (Dead 5 8) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 4 9 0 (PropStar 4 8 1
    (PropStar 3 8 0 (PropStar 3 7 1 (PropStar 1 8 2 (PropStar 8 11 1 (PropStar 8 14 0
    (PropStar 3 14 1 (PropStar 8 13 2 (PropStar 1 13 1 (Dead 6 13) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 9 2 (PropStar 9 11 1 (PropStar 9 13 2 (PropStar 6 13 1 (Dead 1 13) ) ) ) ) ) ) ) ) )
    (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 5 14 2 (PropStar 8 14 1
    (PropStar 6 9 2 (DegClear 12 1 (S 9 11 (PropStar 9 11 0 (PropStar 8 11 2 (PropStar 3 9 1
    (PropStar 1 4 1 (PropStar 5 11 1 (DegForce 9 1 (PropStar 3 9 1 (S 4 8 (PropStar 4 8 0
    (PropStar 4 9 2 (PropStar 2 9 0 (PropStar 4 7 1 (PropStar 4 10 0 (PropStar 3 7 0
    (PropStar 10 13 1 (PropStar 4 6 0 (DegClear 10 1 (PropStar 3 10 2 (S 1 2 X (PropStar 1 2 1
    (PropStar 2 8 2 (PropStar 2 11 1 (Dead 5 11) ) ) ) (PropStar 1 2 2 (PropStar 2 11 1 (Dead 11 14)
    ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 8 2 (PropStar 4 6 0 (PropStar 4 5 1 (PropStar 4 11 0
    (PropStar 4 9 2 (PropStar 2 9 0 (PropStar 4 10 1 (Dead 7 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 9 11 1 (PropStar 9 13 2 (PropStar 7 13 0 (PropStar 6 13 1 (Dead 1 13) ) ) ) ) X ) ) )
    ) ) ) ) ) X ) ) X ) ) ) ) ) ) (PropStar 3 4 2 (PropStar 4 12 0 (S 4 13 X (PropStar 4 13 1
    (PropStar 1 3 2 (PropStar 2 4 2 (S 4 10 (PropStar 4 10 0 (S 6 12 (PropStar 6 12 0
    (PropStar 4 6 2 (PropStar 6 11 1 (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0
    (PropStar 4 9 1 (PropStar 9 13 0 (PropStar 1 9 2 (PropStar 9 14 1 (PropStar 9 11 0
    (PropStar 3 9 1 (PropStar 4 14 2 (PropStar 6 14 0 (PropStar 8 12 2 (PropStar 5 12 1
    (PropStar 5 14 2 (PropStar 5 10 2 (PropStar 8 13 1 (Dead 10 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 2 1 (PropStar 2 6 0 (PropStar 1 9 1 (PropStar 4 9 0
    (PropStar 9 12 2 (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 5 12 2
    (PropStar 2 5 1 (PropStar 3 5 0 (PropStar 9 10 1 (PropStar 9 13 0 (PropStar 8 13 1 (Dead 4 13) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 12 0 (PropStar 4 8 2 (PropStar 4 6 0 (PropStar 9 12 1 (PropStar 1 9 2
    (PropStar 9 14 0 (PropStar 4 13 1 (PropStar 8 11 1 (PropStar 8 14 2 (PropStar 5 14 1 (Dead 4 14)
    ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 2 1 (PropStar 1 9 1
    (PropStar 9 12 0 (PropStar 4 9 2 (PropStar 2 9 0 (PropStar 4 6 0 (PropStar 8 12 1
    (PropStar 8 14 0 (PropStar 4 13 1 (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 5 12 2
    (PropStar 2 5 1 (PropStar 3 5 0 (PropStar 6 10 1 (PropStar 9 11 1 (PropStar 9 14 2
    (PropStar 7 14 1 (Dead 4 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 10 2
    (PropStar 3 10 1 (PropStar 2 10 0 (PropStar 2 11 1 (PropStar 2 14 2 (PropStar 1 2 1
    (PropStar 3 13 0 (S 6 12 (PropStar 6 12 0 (PropStar 4 6 2 (PropStar 2 6 0 (PropStar 6 10 1
    (PropStar 3 6 0 (PropStar 6 13 2 (PropStar 6 11 1 (DegClear 4 2 (DegClear 6 0 (PropStar 6 14 2
    (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 8 12 2 (PropStar 2 8 0 (PropStar 4 9 1
    (PropStar 9 13 0 (PropStar 9 14 1 (PropStar 3 9 2 (Dead 1 9) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 12 2 (PropStar 2 9 0 (PropStar 4 13 1
    (PropStar 8 13 0 (PropStar 8 14 1 (Dead 3 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 4 8 2 (PropStar 2 8 0
    (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 9 10 2 (PropStar 7 10 1
    (PropStar 7 12 2 (PropStar 3 7 0 (PropStar 3 8 1 (Dead 8 10) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 4 9 2 (PropStar 2 9 0
    (PropStar 4 6 0 (PropStar 8 12 1 (PropStar 8 14 0 (PropStar 8 10 2 (PropStar 5 10 1
    (PropStar 5 12 2 (PropStar 3 5 0 (PropStar 3 9 1 (Dead 9 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) (PropStar 4 13 2 (S 6 12 (PropStar 6 12 0 (PropStar 4 6 2 (PropStar 6 13 1
    (PropStar 6 11 2 (PropStar 4 11 1 (S 1 8 X (PropStar 1 8 1 (PropStar 4 8 0 (PropStar 4 9 1
    (PropStar 9 11 0 (PropStar 1 9 2 (PropStar 8 11 1 (PropStar 8 12 2 (PropStar 5 12 1
    (PropStar 5 10 2 (PropStar 7 10 1 (PropStar 7 12 2 (PropStar 9 12 1 (PropStar 9 14 0
    (PropStar 5 14 2 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 2 1 (PropStar 2 6 0 (PropStar 1 9 1 (PropStar 4 9 0 (PropStar 9 12 2
    (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 5 12 2 (PropStar 2 5 1
    (PropStar 3 5 0 (PropStar 2 9 0 (PropStar 3 6 1 (PropStar 3 13 0 (PropStar 3 14 1
    (PropStar 5 13 2 (PropStar 4 5 1 (PropStar 4 8 1 (PropStar 8 11 0 (PropStar 3 8 1
    (PropStar 8 14 0 (PropStar 7 14 2 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 4 8 2
    (PropStar 8 13 1 (PropStar 8 11 2 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0
    (PropStar 4 6 0 (PropStar 4 11 1 (PropStar 5 11 0 (PropStar 9 11 1 (Dead 11 13) ) ) ) ) ) ) ) )
    ) ) ) ) (PropStar 1 8 2 (S 1 9 X (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 4 9 2
    (PropStar 9 13 1 (PropStar 9 11 2 (PropStar 4 6 0 (PropStar 4 11 1 (PropStar 7 11 0
    (PropStar 8 11 1 (PropStar 8 14 0 (PropStar 8 13 2 (Dead 1 13) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 9 2 (DegForce 1 1 (PropStar 1 2 1 (PropStar 2 13 0 (PropStar 1 6 1 (PropStar 2 12 2
    (PropStar 2 6 0 (PropStar 6 13 2 (PropStar 4 6 0 (S 8 11 (PropStar 8 11 0 (PropStar 8 12 1
    (PropStar 8 14 0 (PropStar 9 11 1 (Dead 11 14) ) ) ) ) (PropStar 8 11 1 (PropStar 8 13 0
    (Dead 13 14) ) ) X ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 11 1 (PropStar 3 14 0
    (PropStar 1 3 2 (PropStar 1 13 1 (S 4 12 (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 3 4 1
    (PropStar 2 4 2 (PropStar 2 11 0 (S 6 12 (PropStar 6 12 0 (PropStar 4 6 2 (Dead 6 13) ) ) X
    (PropStar 6 12 2 (S 8 12 (PropStar 8 12 0 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0
    (PropStar 3 9 1 (PropStar 9 10 2 (PropStar 7 10 1 (PropStar 9 11 0 (PropStar 2 9 2
    (PropStar 2 10 1 (PropStar 2 7 0 (PropStar 2 6 1 (Dead 1 6) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 8 12 1 (PropStar 1 8 2 (PropStar 8 14 0 (PropStar 3 8 1 (PropStar 8 11 0
    (PropStar 2 8 2 (PropStar 1 2 1 (PropStar 2 6 0 (PropStar 6 13 2 (PropStar 4 8 0 (PropStar 2 3 1
    (PropStar 8 10 2 (PropStar 5 10 1 (Dead 2 10) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) ) X
    (PropStar 2 4 2 (S 1 2 X (PropStar 1 2 1 (PropStar 2 12 0 (PropStar 2 4 2 (PropStar 4 13 0
    (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 3 8 (PropStar 3 8 0 (PropStar 3 9 1
    (PropStar 9 11 0 (PropStar 8 11 1 (Dead 11 14) ) ) ) ) (PropStar 3 8 1 (PropStar 8 11 0
    (PropStar 9 11 1 (PropStar 9 14 0 (Dead 3 14) ) ) ) ) X ) ) ) ) ) ) ) ) (PropStar 1 2 2
    (PropStar 2 11 0 (PropStar 2 12 1 (PropStar 2 4 2 (PropStar 2 14 0 (S 6 13 (PropStar 6 13 0
    (PropStar 6 12 2 (PropStar 4 6 0 (PropStar 4 13 2 (PropStar 3 4 1 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 12 0 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (Dead 2 14) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 8 12 1 (PropStar 8 14 0
    (Dead 2 14) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0
    (PropStar 8 12 2 (PropStar 4 8 0 (PropStar 4 13 2 (PropStar 9 13 1 (PropStar 1 9 2
    (PropStar 9 11 0 (Dead 2 11) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 13 0 (PropStar 9 12 2 (PropStar 4 9 0 (PropStar 4 13 2 (PropStar 6 12 0
    (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 2 7 0 (PropStar 2 8 1 (Dead 8 13) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) (PropStar 1 3 2 (S 3 12 (PropStar 3 12 0
    (PropStar 3 11 1 (PropStar 1 3 2 (PropStar 1 13 1 (S 1 2 X (PropStar 1 2 1 (S 1 14 X
    (PropStar 1 14 1 (DegClear 1 1 (PropStar 1 8 2 (PropStar 1 9 2 (S 8 12 (PropStar 8 12 0
    (PropStar 8 11 1 (Dead 3 11) ) ) (PropStar 8 12 1 (S 6 14 (PropStar 6 14 0 (PropStar 6 13 2
    (S 2 6 (PropStar 2 6 0 (PropStar 2 4 2 (PropStar 4 14 0 (PropStar 4 6 2 (Dead 6 13) ) ) ) ) X
    (PropStar 2 6 2 (PropStar 4 6 0 (PropStar 2 13 0 (PropStar 2 4 2 (Dead 4 14) ) ) ) ) ) ) ) X
    (PropStar 6 14 2 (PropStar 8 14 0 (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 9 14 1
    (PropStar 9 11 0 (Dead 11 12) ) ) ) ) ) ) ) ) X ) ) ) ) ) (PropStar 1 3 2 (PropStar 3 14 0
    (S 1 8 X (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (S 3 9 (PropStar 3 9 0 (PropStar 9 12 1
    (Dead 12 14) ) ) (PropStar 3 9 1 (PropStar 9 11 0 (PropStar 9 12 1 (PropStar 9 14 0
    (PropStar 9 10 2 (PropStar 7 10 1 (S 2 9 (PropStar 2 9 0 (PropStar 2 8 2 (PropStar 4 8 0
    (PropStar 8 11 1 (PropStar 8 14 2 (PropStar 5 14 1 (Dead 2 14) ) ) ) ) ) ) X (PropStar 2 9 2
    (PropStar 2 6 0 (PropStar 2 7 1 (PropStar 2 10 0 (PropStar 2 4 2 (PropStar 6 10 1 (DegClear 9 2
    (S 6 13 (PropStar 6 13 0 (PropStar 7 13 2 (PropStar 3 7 0 (PropStar 5 13 1 (PropStar 5 11 2
    (PropStar 8 11 1 (PropStar 3 8 2 (PropStar 3 6 1 (PropStar 5 8 2 (PropStar 2 5 1 (PropStar 2 4 2
    (PropStar 4 13 0 (PropStar 4 8 2 (Dead 6 8) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 13 2
    (PropStar 8 13 0 (PropStar 7 13 2 (PropStar 3 7 0 (PropStar 3 6 1 (PropStar 5 7 2 (S 3 4 X
    (PropStar 3 4 1 (PropStar 4 9 0 (Dead 9 11) ) ) (PropStar 3 4 2 (PropStar 4 13 0 (PropStar 4 8 2
    (PropStar 2 8 0 (PropStar 4 6 0 (PropStar 3 8 1 (PropStar 8 11 2 (PropStar 5 11 1
    (PropStar 4 11 0 (Dead 6 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) )
    ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 3 8 (PropStar 3 8 0 (PropStar 8 12 1
    (Dead 12 14) ) ) (PropStar 3 8 1 (PropStar 8 11 0 (PropStar 8 12 1 (PropStar 8 14 0
    (PropStar 8 10 2 (PropStar 5 10 1 (S 2 8 (PropStar 2 8 0 (PropStar 2 9 2 (PropStar 4 9 0
    (PropStar 9 11 1 (PropStar 9 14 2 (PropStar 7 14 1 (Dead 2 14) ) ) ) ) ) ) X (PropStar 2 8 2
    (PropStar 2 6 0 (PropStar 2 5 1 (PropStar 2 10 0 (PropStar 2 4 2 (PropStar 6 10 1 (DegClear 8 2
    (S 6 13 (PropStar 6 13 0 (PropStar 5 13 2 (PropStar 3 5 0 (PropStar 7 13 1 (PropStar 7 11 2
    (PropStar 9 11 1 (PropStar 3 9 2 (PropStar 3 6 1 (PropStar 6 9 2 (PropStar 7 9 2 (PropStar 2 7 1
    (PropStar 2 4 2 (PropStar 4 13 0 (PropStar 4 9 2 (Dead 6 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 6 13 2 (PropStar 9 13 0 (PropStar 5 13 2 (PropStar 3 5 0 (PropStar 3 6 1
    (PropStar 5 7 2 (S 3 4 X (PropStar 3 4 1 (PropStar 4 8 0 (Dead 8 11) ) ) (PropStar 3 4 2
    (PropStar 4 13 0 (PropStar 4 9 2 (PropStar 2 9 0 (PropStar 4 6 0 (PropStar 3 9 1
    (PropStar 9 11 2 (PropStar 7 11 1 (PropStar 4 11 0 (Dead 6 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) ) ) ) (PropStar 1 2 2 (PropStar 2 11 0
    (PropStar 2 12 1 (PropStar 2 4 2 (S 2 14 (PropStar 2 14 0 (S 1 14 X (PropStar 1 14 1 (S 4 14
    (PropStar 4 14 0 (PropStar 4 13 2 (PropStar 3 4 1 (PropStar 4 10 1 (S 3 14 (PropStar 3 14 0
    (DegClear 14 0 (PropStar 6 14 2 (PropStar 8 14 1 (PropStar 1 8 2 (PropStar 8 11 0 (Dead 11 12) )
    ) ) ) ) ) X (S 6 14 (PropStar 6 14 0 (PropStar 4 6 2 (Dead 6 13) ) ) X (PropStar 6 14 2 (S 1 8 X
    (PropStar 1 8 1 (PropStar 8 14 0 (PropStar 4 8 2 (Dead 8 13) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 9 14 0 (PropStar 4 9 2 (Dead 9 13) ) ) ) ) ) ) ) ) ) ) ) ) ) X (S 4 6
    (PropStar 4 6 0 (S 6 13 (PropStar 6 13 0 (PropStar 4 13 2 (PropStar 6 14 2 (PropStar 3 4 1
    (S 1 8 X (PropStar 1 8 1 (PropStar 8 14 0 (PropStar 8 13 2 (PropStar 5 13 1 (PropStar 5 10 2
    (PropStar 2 5 0 (PropStar 9 14 1 (PropStar 1 9 2 (PropStar 9 12 0 (Dead 11 12) ) ) ) ) ) ) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 14 0 (PropStar 9 13 2 (PropStar 7 13 1
    (PropStar 7 10 2 (PropStar 2 7 0 (PropStar 2 8 1 (PropStar 8 12 0 (Dead 3 12) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) X (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 8 14 2
    (PropStar 6 14 0 (PropStar 9 13 1 (PropStar 1 9 2 (PropStar 9 11 0 (PropStar 2 9 1 (Dead 9 12) )
    ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0 (PropStar 9 14 2
    (PropStar 6 14 0 (PropStar 4 9 0 (PropStar 4 13 2 (PropStar 8 13 1 (PropStar 8 11 0 (Dead 2 11)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 6 2 (PropStar 6 14 0 (PropStar 6 13 2 (PropStar 2 6 1
    (PropStar 3 6 0 (PropStar 6 12 2 (PropStar 3 14 2 (PropStar 3 4 1 (PropStar 4 13 0
    (PropStar 4 12 1 (PropStar 4 10 0 (PropStar 4 6 2 (DegClear 6 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 13 0 (Dead 4 13) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0
    (Dead 4 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 3 2 (PropStar 3 14 0
    (DegForce 1 1 (PropStar 1 4 1 (PropStar 1 13 1 (S 4 6 (PropStar 4 6 0 (S 8 13 (PropStar 8 13 0
    (PropStar 9 13 2 (PropStar 6 13 0 (PropStar 4 13 2 (PropStar 7 13 1 (PropStar 7 10 2
    (PropStar 2 7 0 (PropStar 5 10 1 (PropStar 5 13 2 (PropStar 3 4 1 (PropStar 3 5 0
    (PropStar 3 9 1 (PropStar 5 7 2 (PropStar 4 5 1 (PropStar 4 10 0 (PropStar 7 11 2
    (PropStar 9 11 0 (PropStar 9 10 1 (PropStar 6 9 2 (PropStar 6 12 1 (Dead 2 12) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 8 13 2 (PropStar 6 13 0 (PropStar 4 13 2 (PropStar 5 13 1
    (PropStar 5 10 2 (PropStar 2 5 0 (PropStar 5 11 2 (PropStar 7 10 1 (PropStar 7 13 2
    (PropStar 3 4 1 (PropStar 3 7 0 (PropStar 3 8 1 (PropStar 8 11 0 (PropStar 7 12 2
    (PropStar 8 10 1 (PropStar 6 8 2 (PropStar 6 12 1 (Dead 2 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) X (PropStar 4 6 2 (PropStar 4 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 14 2
    (PropStar 1 14 1 (PropStar 4 14 0 (PropStar 4 13 2 (PropStar 3 4 1 (PropStar 4 10 1 (S 6 14
    (PropStar 6 14 0 (PropStar 4 6 2 (Dead 6 13) ) ) X (PropStar 6 14 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 14 0 (PropStar 4 8 2 (Dead 8 13) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 14 0 (PropStar 4 9 2 (Dead 9 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 3 12 1 (S 1 2 X (PropStar 1 2 1 (S 3 10 (PropStar 3 10 0 (PropStar 3 11 1
    (PropStar 1 3 2 (PropStar 1 14 1 (S 1 13 X (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 8 2
    (PropStar 1 9 2 (S 3 8 (PropStar 3 8 0 (PropStar 3 9 1 (PropStar 9 11 0 (Dead 11 12) ) ) )
    (PropStar 3 8 1 (PropStar 8 11 0 (Dead 11 12) ) ) X ) ) ) ) ) (PropStar 1 3 2 (S 1 8 X
    (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (S 3 9 (PropStar 3 9 0 (PropStar 9 13 1
    (PropStar 9 11 0 (PropStar 9 10 2 (PropStar 7 10 1 (PropStar 9 12 1 (S 3 5 X (PropStar 3 5 1
    (PropStar 5 11 2 (PropStar 8 11 1 (PropStar 3 8 2 (PropStar 8 14 0 (PropStar 8 13 2
    (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 6 10 1 (Dead 10 13) ) ) ) ) ) ) ) ) )
    (PropStar 3 5 2 (PropStar 3 8 1 (PropStar 8 11 2 (PropStar 5 11 1 (PropStar 5 14 0
    (PropStar 6 14 2 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 9 1 (PropStar 9 11 0
    (Dead 11 12) ) ) X ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 3 8 (PropStar 3 8 0
    (PropStar 8 13 1 (PropStar 8 11 0 (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 8 12 1 (S 3 7 X
    (PropStar 3 7 1 (PropStar 7 11 2 (PropStar 9 11 1 (PropStar 3 9 2 (PropStar 9 14 0
    (PropStar 8 14 2 (PropStar 6 14 0 (PropStar 6 10 1 (PropStar 9 13 2 (Dead 6 13) ) ) ) ) ) ) ) )
    ) (PropStar 3 7 2 (PropStar 3 9 1 (PropStar 9 11 2 (PropStar 7 11 1 (PropStar 7 14 0
    (PropStar 6 14 2 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 8 1 (PropStar 8 11 0
    (Dead 11 12) ) ) X ) ) ) ) ) ) ) ) ) ) ) X (S 1 14 X (PropStar 1 14 1 (S 1 8 X (PropStar 1 8 1
    (DegClear 1 1 (PropStar 1 9 2 (PropStar 1 3 2 (S 9 12 (PropStar 9 12 0 (PropStar 9 11 1
    (Dead 11 13) ) ) (PropStar 9 12 1 (PropStar 3 9 0 (S 9 14 (PropStar 9 14 0 (PropStar 8 14 2
    (PropStar 6 14 0 (PropStar 5 14 1 (PropStar 9 10 2 (PropStar 6 10 1 (PropStar 7 10 1
    (PropStar 3 8 1 (PropStar 6 8 2 (PropStar 9 13 1 (PropStar 9 11 0 (PropStar 3 11 1
    (PropStar 5 11 2 (Dead 8 11) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 9 14 2 (PropStar 6 14 0
    (PropStar 7 14 1 (S 6 10 X (PropStar 6 10 1 (PropStar 6 8 2 (S 2 6 (PropStar 2 6 0
    (PropStar 2 14 2 (PropStar 4 14 0 (PropStar 4 6 2 (PropStar 4 8 0 (PropStar 4 13 1
    (PropStar 9 13 0 (PropStar 3 13 1 (PropStar 3 8 2 (PropStar 3 5 1 (PropStar 2 5 2
    (PropStar 4 10 2 (Dead 3 10) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 6 2 (PropStar 4 6 0
    (PropStar 2 8 0 (PropStar 4 14 2 (PropStar 2 14 0 (PropStar 2 13 1 (PropStar 9 13 0 (Dead 3 13)
    ) ) ) ) ) ) ) ) ) ) (PropStar 6 10 2 (PropStar 9 10 0 (PropStar 8 10 1 (PropStar 9 11 1
    (PropStar 9 13 0 (PropStar 3 13 1 (PropStar 8 13 2 (PropStar 5 13 1 (PropStar 3 5 2 (Dead 5 10)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) (PropStar 1 8 2 (S 8 12 (PropStar 8 12 0
    (PropStar 8 11 1 (PropStar 8 13 2 (PropStar 1 13 1 (PropStar 6 13 0 (PropStar 5 13 1
    (PropStar 5 10 2 (PropStar 6 14 2 (PropStar 8 14 0 (PropStar 9 14 1 (PropStar 1 9 2 (Dead 9 12)
    ) ) ) ) ) ) ) ) ) ) ) (PropStar 8 12 1 (PropStar 3 8 0 (S 1 9 X (PropStar 1 9 1 (DegClear 1 1
    (PropStar 1 13 2 (S 8 14 (PropStar 8 14 0 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 7 14 1
    (PropStar 8 10 2 (PropStar 5 10 1 (PropStar 6 10 1 (PropStar 3 9 1 (PropStar 6 9 2
    (PropStar 8 13 1 (PropStar 8 11 0 (PropStar 3 11 1 (PropStar 7 11 2 (Dead 9 11) ) ) ) ) ) ) ) )
    ) ) ) ) ) X (PropStar 8 14 2 (PropStar 6 14 0 (PropStar 5 14 1 (S 6 10 X (PropStar 6 10 1
    (PropStar 6 9 2 (S 2 6 (PropStar 2 6 0 (PropStar 2 14 2 (PropStar 4 14 0 (PropStar 4 6 2
    (PropStar 4 9 0 (PropStar 4 13 1 (PropStar 8 13 0 (PropStar 3 13 1 (PropStar 3 9 2
    (PropStar 3 7 1 (PropStar 2 7 2 (PropStar 4 10 2 (Dead 3 10) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 2 6 2 (PropStar 4 6 0 (PropStar 2 9 0 (PropStar 4 14 2 (PropStar 2 14 0
    (PropStar 2 13 1 (PropStar 8 13 0 (Dead 3 13) ) ) ) ) ) ) ) ) ) ) (PropStar 6 10 2
    (PropStar 8 10 0 (PropStar 9 10 1 (PropStar 8 11 1 (PropStar 8 13 0 (PropStar 3 13 1
    (PropStar 9 13 2 (PropStar 7 13 1 (PropStar 3 7 2 (Dead 7 10) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 1 9 2 (PropStar 3 9 1 (PropStar 9 12 0 (PropStar 9 11 1 (PropStar 9 13 2
    (PropStar 1 13 1 (PropStar 6 13 0 (PropStar 6 14 2 (PropStar 8 14 0 (Dead 9 14) ) ) ) ) ) ) ) )
    ) ) ) ) X ) ) ) ) (PropStar 1 3 2 (PropStar 3 14 0 (S 1 13 X (PropStar 1 13 1 (S 1 8 X
    (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (S 3 9 (PropStar 3 9 0 (PropStar 9 14 1
    (PropStar 9 11 0 (Dead 11 12) ) ) ) (PropStar 3 9 1 (PropStar 9 12 0 (PropStar 9 11 1
    (PropStar 9 14 0 (PropStar 9 13 2 (PropStar 6 13 0 (PropStar 7 13 1 (PropStar 7 10 2
    (PropStar 5 10 1 (PropStar 5 8 2 (PropStar 8 12 1 (PropStar 8 14 2 (PropStar 6 14 1
    (PropStar 5 7 2 (PropStar 5 14 1 (DegForce 8 1 (S 2 6 (PropStar 2 6 0 (PropStar 2 13 2
    (PropStar 4 13 0 (PropStar 4 8 2 (Dead 6 8) ) ) ) ) X (PropStar 2 6 2 (PropStar 2 9 0 (Dead 8 9)
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (S 3 8 (PropStar 3 8 0 (PropStar 8 14 1 (PropStar 8 11 0 (Dead 11 12) ) ) ) (PropStar 3 8 1
    (PropStar 8 12 0 (PropStar 8 11 1 (PropStar 8 14 0 (PropStar 8 13 2 (PropStar 6 13 0
    (PropStar 5 13 1 (PropStar 5 10 2 (PropStar 7 10 1 (PropStar 7 9 2 (PropStar 9 12 1
    (PropStar 9 14 2 (PropStar 6 14 1 (PropStar 5 7 2 (PropStar 7 14 1 (DegForce 9 1 (S 2 6
    (PropStar 2 6 0 (PropStar 2 13 2 (PropStar 4 13 0 (PropStar 4 9 2 (Dead 6 9) ) ) ) ) X
    (PropStar 2 6 2 (PropStar 2 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) )
    (PropStar 1 3 2 (PropStar 3 13 1 (DegForce 1 1 (PropStar 1 2 1 (PropStar 1 4 1 (S 2 6
    (PropStar 2 6 0 (S 4 6 (PropStar 4 6 0 (S 2 8 (PropStar 2 8 0 (PropStar 2 9 2 (PropStar 2 3 1
    (PropStar 4 9 0 (PropStar 4 8 2 (S 7 10 X (PropStar 7 10 1 (S 2 12 (PropStar 2 12 0
    (PropStar 2 13 2 (S 9 13 (PropStar 9 13 0 (PropStar 4 13 1 (PropStar 5 13 2 (PropStar 7 13 0
    (PropStar 8 13 1 (PropStar 3 4 2 (PropStar 3 8 0 (PropStar 4 10 0 (PropStar 8 11 2 (Dead 4 11) )
    ) ) ) ) ) ) ) ) (PropStar 9 13 1 (S 3 9 (PropStar 3 9 0 (PropStar 9 11 2 (PropStar 2 11 1
    (PropStar 7 11 0 (PropStar 5 7 2 (PropStar 3 5 1 (PropStar 3 4 2 (PropStar 5 12 0
    (PropStar 5 13 2 (Dead 2 13) ) ) ) ) ) ) ) ) ) X (PropStar 3 9 2 (PropStar 3 7 0
    (PropStar 9 10 0 (PropStar 9 11 2 (PropStar 2 11 1 (Dead 7 11) ) ) ) ) ) ) ) X ) ) ) X
    (PropStar 2 12 2 (S 9 12 (PropStar 9 12 0 (PropStar 4 12 1 (PropStar 5 12 2 (PropStar 7 12 0
    (PropStar 8 12 1 (PropStar 3 4 2 (PropStar 3 8 0 (PropStar 4 10 0 (PropStar 8 14 2 (Dead 4 14) )
    ) ) ) ) ) ) ) ) (PropStar 9 12 1 (S 3 9 (PropStar 3 9 0 (PropStar 9 14 2 (S 2 10
    (PropStar 2 10 0 (PropStar 2 14 1 (PropStar 7 14 0 (PropStar 2 11 2 (PropStar 5 7 2
    (PropStar 3 5 1 (PropStar 5 13 0 (PropStar 5 12 2 (Dead 2 12) ) ) ) ) ) ) ) ) X (PropStar 2 10 2
    (PropStar 9 10 0 (PropStar 4 10 1 (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 7 13 0
    (PropStar 5 10 2 (PropStar 3 5 1 (Dead 2 5) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 3 9 2
    (PropStar 3 7 0 (PropStar 9 10 0 (PropStar 9 14 2 (PropStar 3 6 1 (PropStar 7 14 1
    (PropStar 2 14 0 (PropStar 2 4 2 (PropStar 4 10 1 (PropStar 4 13 0 (Dead 12 13) ) ) ) ) ) ) ) )
    ) ) ) ) X ) ) ) ) (PropStar 7 10 2 (PropStar 3 7 0 (PropStar 5 10 1 (S 3 8 X (PropStar 3 8 1
    (S 5 12 (PropStar 5 12 0 (PropStar 5 13 2 (PropStar 8 13 0 (PropStar 2 13 2 (PropStar 9 13 1
    (PropStar 9 10 0 (PropStar 4 10 2 (PropStar 3 4 1 (PropStar 4 13 0 (PropStar 4 12 2 (Dead 8 12)
    ) ) ) ) ) ) ) ) ) ) X (PropStar 5 12 2 (PropStar 8 12 0 (PropStar 2 12 2 (PropStar 8 13 2
    (PropStar 5 13 0 (PropStar 6 13 1 (PropStar 9 12 1 (PropStar 9 10 0 (PropStar 4 10 2
    (PropStar 3 4 1 (PropStar 4 12 0 (Dead 12 13) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 8 2
    (PropStar 3 4 1 (PropStar 3 5 0 (PropStar 3 6 1 (DegClear 3 1 (S 2 12 (PropStar 2 12 0
    (PropStar 2 13 2 (PropStar 4 13 0 (PropStar 6 8 2 (PropStar 8 12 1 (PropStar 8 10 0
    (PropStar 8 14 2 (PropStar 4 14 1 (Dead 5 14) ) ) ) ) ) ) ) ) X (PropStar 2 12 2
    (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 2 13 0 (PropStar 8 13 1 (PropStar 8 10 0
    (PropStar 8 11 2 (PropStar 4 11 1 (Dead 5 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 2 8 2 (PropStar 2 3 1 (PropStar 4 8 0 (PropStar 4 9 2 (S 5 10 X (PropStar 5 10 1
    (S 2 12 (PropStar 2 12 0 (PropStar 2 13 2 (S 8 13 (PropStar 8 13 0 (PropStar 4 13 1
    (PropStar 7 13 2 (PropStar 5 13 0 (PropStar 9 13 1 (PropStar 3 4 2 (PropStar 3 9 0
    (PropStar 4 10 0 (PropStar 9 11 2 (Dead 4 11) ) ) ) ) ) ) ) ) ) (PropStar 8 13 1 (S 3 8
    (PropStar 3 8 0 (PropStar 8 11 2 (PropStar 2 11 1 (PropStar 5 11 0 (PropStar 5 7 2
    (PropStar 3 7 1 (PropStar 3 4 2 (PropStar 7 12 0 (PropStar 7 13 2 (Dead 2 13) ) ) ) ) ) ) ) ) )
    X (PropStar 3 8 2 (PropStar 3 5 0 (PropStar 8 10 0 (PropStar 8 11 2 (PropStar 2 11 1 (Dead 5 11)
    ) ) ) ) ) ) ) X ) ) ) X (PropStar 2 12 2 (S 8 12 (PropStar 8 12 0 (PropStar 4 12 1
    (PropStar 7 12 2 (PropStar 5 12 0 (PropStar 9 12 1 (PropStar 3 4 2 (PropStar 3 9 0
    (PropStar 4 10 0 (PropStar 9 14 2 (Dead 4 14) ) ) ) ) ) ) ) ) ) (PropStar 8 12 1 (S 3 8
    (PropStar 3 8 0 (PropStar 8 14 2 (S 2 10 (PropStar 2 10 0 (PropStar 2 14 1 (PropStar 5 14 0
    (PropStar 2 11 2 (PropStar 5 7 2 (PropStar 3 7 1 (PropStar 7 13 0 (PropStar 7 12 2 (Dead 2 12) )
    ) ) ) ) ) ) ) X (PropStar 2 10 2 (PropStar 8 10 0 (PropStar 4 10 1 (PropStar 4 12 0
    (PropStar 4 13 2 (PropStar 5 13 0 (PropStar 7 10 2 (PropStar 3 7 1 (Dead 2 7) ) ) ) ) ) ) ) ) )
    ) ) X (PropStar 3 8 2 (PropStar 3 5 0 (PropStar 8 10 0 (PropStar 8 14 2 (PropStar 3 6 1
    (PropStar 5 14 1 (PropStar 2 14 0 (PropStar 2 4 2 (PropStar 4 10 1 (PropStar 4 13 0 (Dead 12 13)
    ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) (PropStar 5 10 2 (PropStar 3 5 0 (PropStar 7 10 1 (S 3 9 X
    (PropStar 3 9 1 (S 7 12 (PropStar 7 12 0 (PropStar 7 13 2 (PropStar 9 13 0 (PropStar 2 13 2
    (PropStar 8 13 1 (PropStar 8 10 0 (PropStar 4 10 2 (PropStar 3 4 1 (PropStar 4 13 0
    (PropStar 4 12 2 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) X (PropStar 7 12 2 (PropStar 9 12 0
    (PropStar 2 12 2 (PropStar 8 12 1 (PropStar 8 10 0 (PropStar 4 10 2 (PropStar 3 4 1
    (PropStar 4 12 0 (PropStar 9 13 2 (Dead 4 13) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 9 2
    (PropStar 3 4 1 (PropStar 3 7 0 (PropStar 3 6 1 (DegClear 3 1 (S 2 12 (PropStar 2 12 0
    (PropStar 2 13 2 (PropStar 4 13 0 (PropStar 6 9 2 (PropStar 8 13 1 (PropStar 8 10 0
    (PropStar 8 11 2 (PropStar 5 11 1 (Dead 2 11) ) ) ) ) ) ) ) ) X (PropStar 2 12 2
    (PropStar 4 12 0 (PropStar 4 13 2 (PropStar 2 13 0 (PropStar 8 12 1 (PropStar 8 10 0
    (PropStar 8 14 2 (PropStar 5 14 1 (Dead 2 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    X (PropStar 4 6 2 (PropStar 4 8 0 (Dead 8 9) ) ) ) ) X (PropStar 2 6 2 (PropStar 2 8 0
    (Dead 8 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 2 2 (PropStar 2 12 0 (PropStar 2 11 1
    (PropStar 2 13 2 (PropStar 1 13 1 (PropStar 4 13 0 (PropStar 3 11 0 (S 2 14 (PropStar 2 14 0
    (S 1 14 X (PropStar 1 14 1 (S 6 13 (PropStar 6 13 0 (PropStar 4 6 2 (Dead 6 14) ) ) X
    (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 4 8 2 (Dead 8 14) ) ) )
    (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0 (PropStar 4 9 2 (Dead 9 14) ) ) )
    ) ) ) ) ) ) (PropStar 1 3 2 (PropStar 3 14 0 (DegForce 1 1 (PropStar 1 4 1 (PropStar 1 13 1
    (S 4 6 (PropStar 4 6 0 (PropStar 6 13 2 (PropStar 8 13 0 (Dead 9 13) ) ) ) X (PropStar 4 6 2
    (PropStar 4 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 14 2 (PropStar 4 14 1 (Dead 1 14) )
    ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) ) ) (PropStar 1 6 2 (PropStar 1 4 1 (S 1 11 X (PropStar 1 11 1
    (PropStar 1 3 2 (PropStar 1 6 2 (S 6 13 (PropStar 6 13 0 (PropStar 6 14 1 (PropStar 6 12 2
    (PropStar 1 12 1 (PropStar 8 12 0 (Dead 9 12) ) ) ) ) ) (PropStar 6 13 1 (S 6 11
    (PropStar 6 11 0 (PropStar 6 10 2 (S 3 13 (PropStar 3 13 0 (PropStar 3 14 1 (PropStar 1 3 2
    (PropStar 1 12 1 (DegClear 1 1 (PropStar 1 2 2 (PropStar 2 14 0 (PropStar 2 13 1 (PropStar 2 6 0
    (PropStar 2 4 2 (PropStar 4 11 0 (PropStar 4 12 2 (PropStar 3 4 1 (PropStar 6 14 1
    (PropStar 3 6 0 (PropStar 6 12 2 (PropStar 8 12 0 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 3 13 1 (PropStar 3 6 0 (S 1 2 X (PropStar 1 2 1 (DegClear 1 1 (PropStar 1 12 2
    (PropStar 6 12 1 (PropStar 6 14 0 (PropStar 3 14 1 (DegClear 6 0 (S 2 8 (PropStar 2 8 0
    (PropStar 2 9 2 (PropStar 4 9 0 (PropStar 4 8 2 (PropStar 4 6 1 (PropStar 2 3 1 (PropStar 3 7 2
    (PropStar 3 5 1 (PropStar 3 4 2 (PropStar 4 11 0 (PropStar 4 12 2 (PropStar 5 14 2
    (PropStar 7 11 1 (Dead 11 14) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 8 2 (PropStar 4 8 0
    (PropStar 4 9 2 (PropStar 4 6 1 (PropStar 2 6 1 (PropStar 2 9 0 (PropStar 2 3 1 (PropStar 3 5 2
    (PropStar 3 7 1 (PropStar 3 4 2 (PropStar 4 11 0 (PropStar 4 12 2 (PropStar 2 12 0
    (PropStar 2 8 2 (Dead 8 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 2 2
    (PropStar 2 13 0 (PropStar 2 14 1 (PropStar 2 12 2 (PropStar 1 12 1 (PropStar 3 14 0
    (PropStar 4 12 0 (PropStar 4 11 2 (PropStar 2 11 0 (PropStar 6 14 1 (Dead 2 14) ) ) ) ) ) ) ) )
    ) ) ) ) ) X ) ) ) X (PropStar 6 11 2 (PropStar 8 11 0 (Dead 9 11) ) ) ) ) X ) ) ) )
    (PropStar 1 11 2 (S 4 8 (PropStar 4 8 0 (PropStar 4 9 2 (S 1 2 X (PropStar 1 2 1 (PropStar 2 9 0
    (PropStar 2 8 2 (PropStar 2 3 1 (S 3 6 (PropStar 3 6 0 (PropStar 3 5 2 (PropStar 3 7 1
    (PropStar 3 4 2 (S 5 10 X (PropStar 5 10 1 (S 6 11 (PropStar 6 11 0 (PropStar 3 11 1
    (PropStar 7 11 2 (PropStar 5 11 1 (S 1 13 X (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 3 2
    (PropStar 3 14 0 (PropStar 1 6 2 (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) (PropStar 1 13 2
    (PropStar 3 13 0 (PropStar 3 14 2 (PropStar 1 14 1 (PropStar 4 14 0 (PropStar 5 14 0
    (PropStar 1 12 2 (PropStar 3 12 1 (PropStar 4 5 1 (PropStar 4 10 2 (PropStar 2 10 0
    (PropStar 2 8 2 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 6 11 1 (S 1 13 X
    (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 3 2 (PropStar 1 6 2 (PropStar 6 14 0 (PropStar 3 14 1
    (PropStar 3 12 0 (Dead 11 12) ) ) ) ) ) ) ) (PropStar 1 13 2 (PropStar 6 13 0 (PropStar 3 13 1
    (PropStar 5 13 2 (Dead 7 13) ) ) ) ) ) ) X ) ) (PropStar 5 10 2 (PropStar 7 10 1
    (PropStar 3 10 0 (PropStar 3 11 1 (PropStar 3 14 2 (PropStar 1 14 1 (PropStar 4 14 0
    (PropStar 1 12 2 (PropStar 4 10 2 (PropStar 8 14 2 (PropStar 2 14 0 (PropStar 2 10 1
    (PropStar 2 13 2 (PropStar 4 13 1 (PropStar 1 13 2 (PropStar 3 13 0 (PropStar 6 13 1
    (PropStar 6 11 0 (PropStar 4 6 0 (PropStar 4 11 2 (PropStar 2 11 0 (PropStar 2 12 2
    (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    (PropStar 2 3 1 (PropStar 2 6 0 (S 1 12 X (PropStar 1 12 1 (PropStar 1 14 2 (DegClear 1 1
    (PropStar 1 13 2 (S 2 12 (PropStar 2 12 0 (PropStar 9 12 2 (PropStar 4 12 0 (PropStar 6 12 1
    (PropStar 6 14 0 (PropStar 6 10 2 (PropStar 6 13 1 (PropStar 3 13 0 (PropStar 3 12 2
    (PropStar 3 14 1 (PropStar 2 14 2 (PropStar 6 11 0 (PropStar 3 11 0 (PropStar 5 8 2
    (DegClear 6 0 (PropStar 4 6 1 (PropStar 4 13 2 (PropStar 2 13 1 (PropStar 2 11 2
    (PropStar 4 11 1 (PropStar 7 11 2 (PropStar 2 7 1 (PropStar 4 14 0 (PropStar 5 11 1
    (PropStar 8 14 1 (PropStar 3 8 0 (Dead 8 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    X (PropStar 2 12 2 (PropStar 8 12 0 (Dead 4 12) ) ) ) ) ) ) ) (PropStar 1 12 2 (S 3 11
    (PropStar 3 11 0 (PropStar 3 12 1 (PropStar 6 12 0 (PropStar 2 12 2 (PropStar 6 11 1
    (PropStar 6 13 2 (PropStar 1 13 1 (PropStar 8 13 0 (Dead 9 13) ) ) ) ) ) ) ) ) (PropStar 3 11 1
    (PropStar 6 11 0 (PropStar 6 12 1 (PropStar 2 11 2 (PropStar 6 10 2 (PropStar 3 12 0
    (PropStar 1 3 2 (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 14 2 (PropStar 6 14 0
    (PropStar 3 14 0 (DegClear 6 0 (PropStar 4 6 1 (PropStar 3 4 2 (PropStar 4 13 0 (PropStar 8 13 2
    (PropStar 2 13 0 (PropStar 4 12 2 (PropStar 2 12 1 (PropStar 2 14 2 (PropStar 4 14 1
    (PropStar 7 14 2 (PropStar 2 7 1 (PropStar 4 11 0 (PropStar 5 14 1 (PropStar 8 11 1
    (PropStar 3 8 0 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) )
    X ) ) ) ) ) (PropStar 1 2 2 (S 1 13 X (PropStar 1 13 1 (S 8 13 (PropStar 8 13 0 (PropStar 9 13 2
    (Dead 4 13) ) ) X (PropStar 8 13 2 (S 6 11 (PropStar 6 11 0 (S 6 12 X (PropStar 6 12 1
    (PropStar 6 10 2 (S 2 6 (PropStar 2 6 0 (PropStar 2 11 1 (PropStar 3 11 0 (PropStar 3 6 1
    (PropStar 1 3 2 (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 6 14 0 (Dead 2 14) ) ) ) ) ) ) ) )
    (PropStar 2 6 1 (PropStar 3 6 0 (PropStar 3 11 1 (PropStar 2 11 0 (PropStar 2 12 2
    (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 6 14 0 (Dead 3 14) ) ) ) ) ) ) ) ) X ) ) )
    (PropStar 6 12 2 (PropStar 1 12 1 (PropStar 8 12 0 (Dead 9 12) ) ) ) ) ) (PropStar 6 11 1
    (PropStar 6 13 0 (PropStar 6 14 2 (PropStar 1 14 1 (PropStar 8 14 0 (Dead 9 14) ) ) ) ) ) X ) )
    ) ) (PropStar 1 13 2 (DegForce 1 1 (PropStar 1 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) X
    (PropStar 4 8 2 (S 1 2 X (PropStar 1 2 1 (PropStar 2 8 0 (PropStar 2 9 2 (PropStar 2 3 1
    (PropStar 4 9 0 (S 3 6 (PropStar 3 6 0 (PropStar 3 7 2 (PropStar 3 5 1 (PropStar 3 4 2 (S 7 10 X
    (PropStar 7 10 1 (S 6 11 (PropStar 6 11 0 (PropStar 3 11 1 (PropStar 5 11 2 (PropStar 7 11 1
    (S 1 13 X (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 3 2 (PropStar 3 14 0 (PropStar 1 6 2
    (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) (PropStar 1 13 2 (PropStar 3 13 0 (PropStar 3 14 2
    (PropStar 1 14 1 (PropStar 4 14 0 (PropStar 7 14 0 (PropStar 1 12 2 (PropStar 3 12 1
    (PropStar 4 7 1 (PropStar 4 10 2 (PropStar 2 10 0 (PropStar 2 9 2 (Dead 9 14) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) (PropStar 6 11 1 (S 1 13 X (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 3 2
    (PropStar 1 6 2 (PropStar 6 14 0 (PropStar 3 14 1 (PropStar 3 12 0 (Dead 11 12) ) ) ) ) ) ) )
    (PropStar 1 13 2 (PropStar 6 13 0 (PropStar 3 13 1 (PropStar 5 13 2 (Dead 7 13) ) ) ) ) ) ) X )
    ) (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 3 10 0 (PropStar 3 11 1 (PropStar 3 14 2
    (PropStar 1 14 1 (PropStar 4 14 0 (PropStar 1 12 2 (PropStar 4 10 2 (PropStar 9 14 2
    (PropStar 2 14 0 (PropStar 2 10 1 (PropStar 2 13 2 (PropStar 4 13 1 (PropStar 1 13 2
    (PropStar 3 13 0 (PropStar 6 13 1 (PropStar 6 11 0 (PropStar 4 6 0 (PropStar 4 11 2
    (PropStar 2 11 0 (PropStar 2 12 2 (PropStar 6 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 3 1 (PropStar 2 6 0 (S 1 12 X (PropStar 1 12 1
    (PropStar 1 14 2 (DegClear 1 1 (PropStar 1 13 2 (S 2 12 (PropStar 2 12 0 (PropStar 8 12 2
    (PropStar 4 12 0 (PropStar 6 12 1 (PropStar 6 14 0 (PropStar 6 10 2 (PropStar 6 13 1
    (PropStar 3 13 0 (PropStar 3 12 2 (PropStar 3 14 1 (PropStar 2 14 2 (PropStar 6 11 0
    (PropStar 3 11 0 (PropStar 7 9 2 (DegClear 6 0 (PropStar 4 6 1 (PropStar 4 13 2 (PropStar 2 13 1
    (PropStar 2 11 2 (PropStar 4 11 1 (PropStar 5 11 2 (PropStar 2 5 1 (PropStar 4 14 0
    (PropStar 7 11 1 (PropStar 9 14 1 (PropStar 3 9 0 (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) X (PropStar 2 12 2 (PropStar 9 12 0 (Dead 4 12) ) ) ) ) ) ) ) (PropStar 1 12 2
    (S 3 11 (PropStar 3 11 0 (PropStar 3 12 1 (PropStar 6 12 0 (PropStar 2 12 2 (PropStar 6 11 1
    (PropStar 6 13 2 (PropStar 1 13 1 (PropStar 8 13 0 (Dead 9 13) ) ) ) ) ) ) ) ) (PropStar 3 11 1
    (PropStar 6 11 0 (PropStar 6 12 1 (PropStar 2 11 2 (PropStar 6 10 2 (PropStar 3 12 0
    (PropStar 1 3 2 (PropStar 1 13 1 (DegClear 1 1 (PropStar 1 14 2 (PropStar 6 14 0
    (PropStar 3 14 0 (DegClear 6 0 (PropStar 4 6 1 (PropStar 3 4 2 (PropStar 4 13 0 (PropStar 9 13 2
    (PropStar 2 13 0 (PropStar 4 12 2 (PropStar 2 12 1 (PropStar 2 14 2 (PropStar 4 14 1
    (PropStar 5 14 2 (PropStar 2 5 1 (PropStar 4 11 0 (PropStar 7 14 1 (PropStar 9 11 1
    (PropStar 3 9 0 (Dead 9 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) )
    X ) ) ) ) ) ) (PropStar 1 2 2 (S 1 13 X (PropStar 1 13 1 (S 4 13 (PropStar 4 13 0 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 4 12 2 (PropStar 8 12 0 (PropStar 9 12 2
    (PropStar 4 9 0 (PropStar 7 12 1 (PropStar 7 9 2 (PropStar 8 13 2 (PropStar 5 7 2
    (PropStar 5 10 1 (PropStar 5 13 0 (PropStar 6 13 1 (PropStar 6 11 0 (PropStar 6 8 2
    (PropStar 6 12 1 (PropStar 6 7 0 (PropStar 7 14 2 (PropStar 5 14 1 (PropStar 4 14 2
    (PropStar 5 11 2 (PropStar 7 11 1 (PropStar 4 13 0 (PropStar 4 7 1 (PropStar 8 11 1
    (PropStar 8 14 0 (PropStar 9 14 1 (DegClear 12 1 (PropStar 2 12 0 (PropStar 2 11 1 (Dead 8 11) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 12 2 (DegForce 1 1
    (PropStar 1 14 1 (PropStar 4 14 2 (PropStar 8 14 0 (PropStar 9 14 2 (PropStar 4 9 0
    (PropStar 7 14 1 (PropStar 8 13 2 (PropStar 7 9 2 (DegForce 6 2 (PropStar 6 10 2
    (PropStar 8 10 1 (S 5 10 X (PropStar 5 10 1 (PropStar 5 13 0 (PropStar 5 12 2 (PropStar 7 12 0
    (Dead 8 12) ) ) ) ) (PropStar 5 7 2 (PropStar 7 10 1 (PropStar 7 13 0 (PropStar 7 12 2
    (PropStar 6 13 1 (PropStar 6 11 0 (PropStar 7 11 2 (PropStar 5 11 1 (PropStar 5 13 0
    (PropStar 4 5 1 (PropStar 4 12 2 (PropStar 8 12 0 (PropStar 4 7 1 (PropStar 6 12 1
    (PropStar 9 12 1 (PropStar 9 10 0 (PropStar 2 4 2 (DegClear 4 2 (PropStar 3 4 1 (PropStar 4 11 0
    (PropStar 3 4 1 (PropStar 3 6 0 (PropStar 3 5 2 (Dead 5 7) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 4 13 2 (PropStar 8 13 0 (PropStar 9 13 2
    (PropStar 7 13 1 (PropStar 7 10 2 (PropStar 5 10 1 (PropStar 4 9 0 (PropStar 4 5 1 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 8 12 2 (PropStar 5 12 0 (PropStar 6 12 1
    (PropStar 6 14 0 (PropStar 4 12 0 (PropStar 6 8 2 (PropStar 6 13 1 (PropStar 6 7 0
    (PropStar 7 9 2 (PropStar 5 7 2 (PropStar 5 11 1 (PropStar 4 11 2 (PropStar 5 14 2
    (PropStar 7 14 1 (PropStar 4 12 0 (PropStar 4 7 1 (PropStar 8 14 1 (PropStar 8 11 0
    (PropStar 9 11 1 (DegClear 12 0 (DegClear 13 1 (PropStar 2 13 0 (PropStar 2 14 1 (Dead 8 14) ) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 12 2 (DegForce 1 1 (PropStar 1 14 1
    (PropStar 8 14 2 (PropStar 4 14 0 (PropStar 4 10 2 (PropStar 7 9 2 (DegForce 6 2 (S 2 10
    (PropStar 2 10 0 (PropStar 2 11 1 (PropStar 2 13 0 (PropStar 2 8 1 (PropStar 3 11 0
    (PropStar 3 12 1 (Dead 2 12) ) ) ) ) ) ) (PropStar 2 10 1 (PropStar 2 13 0 (Dead 12 13) ) ) X )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 13 2 (DegForce 1 1 (PropStar 1 12 1
    (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 1 4 2 (S 1 6 X (PropStar 1 2 1 (S 1 11 X
    (PropStar 1 11 1 (PropStar 1 3 2 (PropStar 1 4 2 (S 3 13 (PropStar 3 13 0 (PropStar 3 14 1
    (PropStar 4 14 0 (PropStar 4 13 1 (PropStar 1 3 2 (PropStar 1 12 1 (PropStar 2 4 2 (S 2 11
    (PropStar 2 11 0 (PropStar 2 10 1 (PropStar 2 4 2 (S 6 11 (PropStar 6 11 0 (PropStar 2 6 2
    (Dead 6 12) ) ) X (PropStar 6 11 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 11 0 (PropStar 2 8 2
    (Dead 8 12) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 11 0 (PropStar 2 9 2
    (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 4 2 (PropStar 4 11 0 (S 2 6 (PropStar 2 6 0
    (S 6 12 (PropStar 6 12 0 (PropStar 6 11 2 (PropStar 2 4 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 11 0 (PropStar 8 12 2 (PropStar 5 12 1 (PropStar 5 10 2 (PropStar 4 5 0
    (PropStar 9 11 1 (PropStar 1 9 2 (PropStar 9 13 0 (Dead 13 14) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 11 0 (PropStar 9 12 2 (PropStar 7 12 1
    (PropStar 7 10 2 (PropStar 4 7 0 (PropStar 4 8 1 (PropStar 8 13 0 (Dead 3 13) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 8 11 2
    (PropStar 6 11 0 (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (PropStar 4 9 1 (Dead 9 13) )
    ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 9 11 2
    (PropStar 6 11 0 (PropStar 2 9 0 (PropStar 7 11 1 (PropStar 8 12 1 (PropStar 8 14 0
    (PropStar 4 8 1 (Dead 8 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 6 2 (PropStar 6 11 0
    (PropStar 6 12 2 (PropStar 4 6 1 (PropStar 3 6 0 (PropStar 6 13 2 (PropStar 2 12 0
    (PropStar 2 13 1 (PropStar 2 10 0 (PropStar 2 6 2 (DegClear 6 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 12 0 (Dead 2 12) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0
    (Dead 2 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 13 1
    (PropStar 4 13 0 (PropStar 4 14 1 (PropStar 4 12 2 (PropStar 1 12 1 (PropStar 2 12 0
    (PropStar 2 4 2 (PropStar 3 14 0 (PropStar 4 11 0 (S 6 12 (PropStar 6 12 0 (PropStar 2 6 2
    (Dead 6 11) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0 (PropStar 2 8 2
    (Dead 8 11) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 2 9 2
    (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) ) ) (PropStar 1 11 2 (S 1 12 X
    (PropStar 1 12 1 (PropStar 1 14 2 (S 4 11 (PropStar 4 11 0 (S 4 12 X (PropStar 4 12 1
    (PropStar 2 4 2 (PropStar 4 14 0 (S 1 13 X (PropStar 1 13 1 (S 3 11 (PropStar 3 11 0 (S 1 8 X
    (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (S 3 9 (PropStar 3 9 0 (PropStar 9 11 1
    (PropStar 9 14 0 (PropStar 9 13 2 (PropStar 6 13 0 (PropStar 6 12 2 (PropStar 8 12 0
    (PropStar 9 12 1 (Dead 4 12) ) ) ) ) ) ) ) ) (PropStar 3 9 1 (PropStar 4 9 0 (PropStar 9 14 1
    (Dead 11 14) ) ) ) X ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 3 8
    (PropStar 3 8 0 (PropStar 8 11 1 (PropStar 8 14 0 (PropStar 8 13 2 (PropStar 6 13 0
    (PropStar 6 12 2 (PropStar 9 12 0 (PropStar 8 12 1 (Dead 4 12) ) ) ) ) ) ) ) ) (PropStar 3 8 1
    (PropStar 4 8 0 (PropStar 8 14 1 (Dead 11 14) ) ) ) X ) ) ) ) ) ) (PropStar 3 11 1
    (PropStar 3 14 0 (S 2 11 (PropStar 2 11 0 (PropStar 2 3 1 (S 6 13 (PropStar 6 13 0
    (PropStar 6 12 2 (PropStar 2 6 0 (PropStar 2 4 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 12 0
    (PropStar 9 12 1 (PropStar 1 9 2 (PropStar 9 14 0 (Dead 4 14) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0 (PropStar 8 12 1 (PropStar 8 14 0 (Dead 4 14) ) )
    ) ) ) ) ) ) ) ) ) X (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 8 12 2
    (PropStar 2 8 0 (PropStar 6 12 0 (PropStar 5 12 1 (PropStar 5 10 2 (PropStar 4 5 0
    (PropStar 7 10 1 (PropStar 2 7 2 (Dead 7 12) ) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1
    (PropStar 1 9 1 (PropStar 9 13 0 (PropStar 9 12 2 (PropStar 2 9 0 (PropStar 6 12 0
    (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 4 7 0 (PropStar 4 8 1 (PropStar 2 13 2 (Dead 4 13) )
    ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (S 1 8 X (PropStar 1 8 1 (DegClear 1 1 (PropStar 1 9 2 (S 3 9
    (PropStar 3 9 0 (PropStar 9 14 1 (PropStar 9 11 0 (PropStar 9 12 2 (PropStar 6 12 0
    (PropStar 6 13 2 (PropStar 8 13 0 (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 4 7 0
    (PropStar 9 13 1 (Dead 10 13) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 9 1 (PropStar 9 11 0 (Dead 4 11)
    ) ) X ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (S 3 8 (PropStar 3 8 0
    (PropStar 8 14 1 (PropStar 8 11 0 (PropStar 8 12 2 (PropStar 6 12 0 (PropStar 5 12 1
    (PropStar 5 10 2 (PropStar 4 5 0 (PropStar 6 13 2 (PropStar 9 13 0 (PropStar 8 13 1 (Dead 10 13)
    ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 8 1 (PropStar 8 11 0 (Dead 4 11) ) ) X ) ) ) ) ) ) ) ) X ) )
    (PropStar 1 13 2 (PropStar 3 4 1 (PropStar 3 13 0 (PropStar 3 14 1 (PropStar 3 11 0
    (DegForce 1 1 (PropStar 1 2 1 (PropStar 1 12 1 (S 2 6 (PropStar 2 6 0 (S 8 12 (PropStar 8 12 0
    (PropStar 9 12 2 (PropStar 6 12 0 (PropStar 7 12 1 (PropStar 7 10 2 (PropStar 4 7 0
    (PropStar 5 10 1 (PropStar 2 12 2 (PropStar 2 5 1 (PropStar 2 10 0 (PropStar 7 14 2
    (PropStar 2 3 1 (PropStar 2 9 0 (PropStar 2 8 2 (PropStar 4 8 1 (PropStar 8 13 2
    (PropStar 5 13 0 (PropStar 3 5 2 (Dead 5 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 8 12 2 (PropStar 6 12 0 (PropStar 5 12 1 (PropStar 5 10 2 (PropStar 4 5 0
    (PropStar 5 14 2 (PropStar 7 10 1 (PropStar 7 12 2 (PropStar 2 7 1 (PropStar 3 7 0
    (PropStar 2 10 0 (PropStar 3 8 1 (PropStar 8 14 0 (PropStar 4 8 2 (PropStar 4 6 1
    (PropStar 6 9 2 (PropStar 8 10 1 (PropStar 8 13 2 (Dead 6 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) X (PropStar 2 6 2 (PropStar 2 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 2 4 2
    (PropStar 2 12 0 (S 2 13 X (PropStar 2 13 1 (PropStar 1 13 2 (PropStar 3 13 0 (PropStar 3 14 1
    (PropStar 3 11 0 (PropStar 4 14 0 (PropStar 4 13 1 (PropStar 2 4 2 (PropStar 2 10 0
    (DegForce 1 1 (PropStar 1 2 1 (PropStar 1 12 1 (S 2 6 (PropStar 2 6 0 (PropStar 6 12 2
    (PropStar 8 12 0 (Dead 9 12) ) ) ) X (PropStar 2 6 2 (PropStar 2 8 0 (Dead 8 9) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) (PropStar 2 4 2 (S 6 12 (PropStar 6 12 0 (PropStar 2 6 2 (PropStar 6 13 1
    (PropStar 6 11 2 (PropStar 2 11 1 (PropStar 3 11 0 (PropStar 1 3 2 (DegForce 1 1 (PropStar 1 2 1
    (PropStar 2 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 12 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 12 0 (PropStar 2 8 2 (PropStar 8 13 1 (PropStar 8 11 2 (PropStar 9 12 1
    (DegOver5 1 2) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 12 0
    (PropStar 2 9 2 (Dead 9 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 4 11 1 (PropStar 3 11 0
    (PropStar 4 14 0 (PropStar 4 13 2 (PropStar 1 13 1 (PropStar 2 13 0 (PropStar 2 4 2 (S 6 13
    (PropStar 6 13 0 (PropStar 2 6 2 (Dead 6 12) ) ) X (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1
    (PropStar 8 13 0 (PropStar 2 8 2 (Dead 8 12) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 13 0 (PropStar 2 9 2 (Dead 9 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) )
    (PropStar 1 12 2 (S 3 11 (PropStar 3 11 0 (PropStar 3 12 1 (PropStar 4 12 0 (PropStar 4 11 1
    (PropStar 4 13 2 (PropStar 1 13 1 (PropStar 2 13 0 (S 4 14 (PropStar 4 14 0 (S 6 13
    (PropStar 6 13 0 (PropStar 2 6 2 (PropStar 6 12 1 (PropStar 6 14 2 (PropStar 2 14 1
    (PropStar 1 3 2 (PropStar 3 14 0 (DegForce 1 1 (PropStar 1 2 1 (PropStar 2 8 0 (Dead 8 9) ) ) )
    ) ) ) ) ) ) ) X (PropStar 6 13 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 2 8 2
    (PropStar 8 12 1 (PropStar 8 14 2 (PropStar 9 13 1 (PropStar 1 9 2 (PropStar 9 11 0
    (PropStar 3 9 1 (Dead 9 12) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 13 0 (PropStar 2 9 2 (PropStar 1 14 1 (Dead 2 14) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 4 14 2 (PropStar 1 14 1 (Dead 2 14) ) ) ) ) ) ) ) ) ) ) (PropStar 3 11 1
    (PropStar 4 11 0 (PropStar 4 12 1 (PropStar 2 4 2 (PropStar 3 12 0 (PropStar 1 3 2
    (PropStar 1 13 1 (S 1 14 X (PropStar 1 14 1 (S 2 14 (PropStar 2 14 0 (PropStar 2 10 1
    (PropStar 2 4 2 (S 6 14 (PropStar 6 14 0 (PropStar 2 6 2 (Dead 6 13) ) ) X (PropStar 6 14 2
    (S 1 8 X (PropStar 1 8 1 (PropStar 8 14 0 (PropStar 2 8 2 (Dead 8 13) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 14 0 (PropStar 2 9 2 (Dead 9 13) ) ) ) ) ) ) ) ) ) ) )
    X (PropStar 2 4 2 (PropStar 4 14 0 (S 2 6 (PropStar 2 6 0 (S 6 13 (PropStar 6 13 0
    (PropStar 6 14 2 (PropStar 2 4 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 14 0 (PropStar 8 13 2
    (PropStar 5 13 1 (PropStar 5 10 2 (PropStar 4 5 0 (PropStar 9 14 1 (PropStar 1 9 2
    (PropStar 9 12 0 (Dead 11 12) ) ) ) ) ) ) ) ) ) (PropStar 1 8 2 (DegForce 1 1 (PropStar 1 9 1
    (PropStar 9 14 0 (PropStar 9 13 2 (PropStar 7 13 1 (PropStar 7 10 2 (PropStar 4 7 0
    (PropStar 4 8 1 (PropStar 8 12 0 (Dead 3 12) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X (PropStar 6 13 2
    (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (PropStar 8 14 2 (PropStar 6 14 0 (PropStar 9 13 1
    (PropStar 1 9 2 (PropStar 9 11 0 (PropStar 4 9 1 (Dead 9 12) ) ) ) ) ) ) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0 (PropStar 9 14 2 (PropStar 6 14 0 (PropStar 2 9 0
    (PropStar 7 14 1 (PropStar 8 13 1 (PropStar 8 11 0 (PropStar 4 8 1 (Dead 8 12) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) X (PropStar 2 6 2 (PropStar 6 14 0 (PropStar 6 13 2 (PropStar 4 6 1 (PropStar 3 6 0
    (PropStar 6 12 2 (PropStar 2 13 0 (PropStar 2 12 1 (PropStar 2 10 0 (PropStar 2 6 2
    (DegClear 6 2 (S 1 8 X (PropStar 1 8 1 (PropStar 8 13 0 (Dead 2 13) ) ) (PropStar 1 8 2
    (DegForce 1 1 (PropStar 1 9 1 (PropStar 9 13 0 (Dead 2 13) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) (PropStar 1 14 2 (PropStar 3 14 0 (PropStar 4 14 0 (DegForce 1 1 (PropStar 1 2 1
    (PropStar 1 13 1 (S 2 6 (PropStar 2 6 0 (S 8 13 (PropStar 8 13 0 (PropStar 9 13 2
    (PropStar 6 13 0 (PropStar 2 13 2 (PropStar 7 13 1 (PropStar 7 10 2 (PropStar 4 7 0
    (PropStar 5 10 1 (PropStar 5 13 2 (PropStar 2 5 1 (PropStar 2 10 0 (PropStar 3 5 0
    (PropStar 3 9 1 (PropStar 7 11 2 (PropStar 9 11 0 (PropStar 5 12 2 (PropStar 8 12 1
    (PropStar 4 8 2 (PropStar 2 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) X
    (PropStar 8 13 2 (PropStar 6 13 0 (PropStar 2 13 2 (PropStar 5 13 1 (PropStar 5 10 2
    (PropStar 4 5 0 (PropStar 5 11 2 (PropStar 7 10 1 (PropStar 7 13 2 (PropStar 2 7 1
    (PropStar 2 10 0 (PropStar 3 7 0 (PropStar 3 8 1 (PropStar 8 11 0 (PropStar 7 12 2
    (PropStar 9 13 0 (PropStar 9 12 1 (PropStar 4 9 2 (PropStar 2 9 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) ) ) ) ) ) ) ) X (PropStar 2 6 2 (PropStar 2 8 0 (Dead 8 9) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) X ) ) ) ) ) ) (PropStar 1 6 2 (PropStar 1 2 1 (S 1 11 X (PropStar 1 11 1 (PropStar 1 13 2
    (PropStar 1 14 2 (DegForce 1 1 (PropStar 1 12 1 (S 6 13 (PropStar 6 13 0 (PropStar 6 14 1
    (PropStar 6 12 2 (PropStar 8 12 0 (Dead 9 12) ) ) ) ) (PropStar 6 13 1 (S 3 13 (PropStar 3 13 0
    (PropStar 3 14 1 (PropStar 4 14 0 (PropStar 4 13 1 (PropStar 4 6 0 (PropStar 6 14 1
    (PropStar 3 6 0 (PropStar 2 4 2 (DegForce 6 1 (PropStar 2 6 1 (S 6 11 (PropStar 6 11 0
    (PropStar 6 8 2 (PropStar 8 12 0 (PropStar 9 12 2 (Dead 6 12) ) ) ) ) X (PropStar 6 11 2
    (PropStar 8 11 0 (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) (PropStar 3 13 1 (PropStar 3 6 0
    (PropStar 4 13 0 (PropStar 4 14 1 (PropStar 3 14 0 (PropStar 6 14 1 (PropStar 4 6 0
    (PropStar 2 4 2 (PropStar 2 12 0 (PropStar 2 4 2 (PropStar 4 11 0 (PropStar 6 11 2
    (PropStar 8 11 0 (Dead 9 11) ) ) ) ) ) ) ) ) ) ) ) ) ) X ) ) X ) ) ) ) ) ) (PropStar 1 11 2
    (S 1 13 X (PropStar 1 13 1 (S 8 13 (PropStar 8 13 0 (PropStar 9 13 2 (PropStar 7 13 1
    (PropStar 7 10 2 (PropStar 5 10 1 (S 6 11 (PropStar 6 11 0 (PropStar 7 11 2 (PropStar 5 11 1
    (S 1 12 X (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 8 12 2 (PropStar 5 12 0 (PropStar 6 12 1
    (PropStar 6 14 0 (PropStar 5 14 2 (PropStar 6 8 2 (PropStar 7 9 2 (PropStar 7 14 1
    (PropStar 8 14 1 (DegClear 13 1 (S 2 8 (PropStar 2 8 0 (PropStar 2 9 2 (Dead 9 13) ) ) X
    (PropStar 2 8 2 (PropStar 2 12 0 (PropStar 2 5 1 (PropStar 2 11 2 (PropStar 2 7 1
    (PropStar 2 13 2 (PropStar 4 13 0 (PropStar 4 14 1 (Dead 8 14) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    ) ) ) ) (PropStar 1 12 2 (PropStar 6 12 1 (PropStar 6 8 2 (DegForce 1 1 (PropStar 1 14 1
    (PropStar 8 14 2 (PropStar 5 14 0 (Dead 6 14) ) ) ) ) ) ) ) ) ) ) ) (PropStar 6 11 1
    (PropStar 6 13 0 (PropStar 6 14 2 (PropStar 1 14 1 (Dead 8 14) ) ) ) ) X ) ) ) ) ) ) X
    (PropStar 8 13 2 (S 6 11 (PropStar 6 11 0 (S 6 12 X (PropStar 6 12 1 (PropStar 6 10 2 (S 3 6
    (PropStar 3 6 0 (PropStar 3 11 1 (PropStar 4 11 0 (PropStar 4 6 1 (PropStar 4 12 2
    (PropStar 1 12 1 (PropStar 1 14 2 (PropStar 6 14 0 (Dead 3 14) ) ) ) ) ) ) ) ) (PropStar 3 6 1
    (PropStar 4 6 0 (PropStar 4 11 1 (PropStar 3 11 0 (PropStar 1 3 2 (PropStar 1 12 1
    (PropStar 1 14 2 (PropStar 6 14 0 (Dead 4 14) ) ) ) ) ) ) ) ) X ) ) ) (PropStar 6 12 2
    (PropStar 1 12 1 (PropStar 9 12 0 (Dead 8 12) ) ) ) ) ) (PropStar 6 11 1 (PropStar 6 13 0
    (PropStar 6 14 2 (PropStar 1 14 1 (PropStar 9 14 0 (Dead 8 14) ) ) ) ) ) X ) ) ) )
    (PropStar 1 13 2 (DegForce 1 1 (PropStar 1 12 1 (Dead 12 14) ) ) ) ) ) ) ) ) ) ) ) ) )

theorem check_k15_deficient_normal : ∃ t : KTree, checkKTree 15 initDom15 t = true :=
  ⟨k15DeficientTree, by decide +kernel⟩

end ClassicalSchur.Clebsch16
