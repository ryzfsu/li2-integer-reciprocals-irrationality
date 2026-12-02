/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35871 20480 43049 24576 30606608489 5000000000 12798561474247245563995394148)
    (Row.mk 43049 24576 6727 3840 30606608489 5000000000 1999886955304110582948032876)
    (Row.mk 6727 3840 71761 40960 30606608489 5000000000 21333319253482641685945902162)
    (Row.mk 71761 40960 107651 61440 382608659 62500000 32001766471693345302815785997)
    (Row.mk 107651 61440 215321 122880 382608659 62500000 64007108118549138578785620500)
    (Row.mk 215321 122880 3589 2048 382608659 62500000 1066844721432276199406081151) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C01
end
