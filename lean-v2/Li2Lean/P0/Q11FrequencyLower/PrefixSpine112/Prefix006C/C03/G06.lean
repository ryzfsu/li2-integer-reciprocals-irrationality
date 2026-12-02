/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5259 4096 157789 122880 60389498727 10000000000 53138572836644115441602687939)
    (Row.mk 157789 122880 9863 7680 60389498727 10000000000 3321386202909501331199794588)
    (Row.mk 9863 7680 52609 40960 60389498727 10000000000 17715261880958224505296762067)
    (Row.mk 52609 40960 78923 61440 30198735459 5000000000 26574696012807418765574862953)
    (Row.mk 78923 61440 31573 24576 30198735459 5000000000 10630599678955055604699453419)
    (Row.mk 31573 24576 13157 10240 30198735459 5000000000 4429717062529896575898021017) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C03
end
