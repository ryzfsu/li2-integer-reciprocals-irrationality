/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12283 10240 29483 24576 14670879299 2500000000 10233473185961248395767998686)
    (Row.mk 29483 24576 73717 61440 14670879299 2500000000 25585490096013337119239479142)
    (Row.mk 73717 61440 49151 40960 14670879299 2500000000 17058198146343537220273632525)
    (Row.mk 49151 40960 9217 7680 58694194107 10000000000 3198638041926329878115150873)
    (Row.mk 9217 7680 147491 122880 58694194107 10000000000 51181822887401896285349661492)
    (Row.mk 147491 122880 4917 4096 58694194107 10000000000 1706181236292522944110473476) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C04
end
