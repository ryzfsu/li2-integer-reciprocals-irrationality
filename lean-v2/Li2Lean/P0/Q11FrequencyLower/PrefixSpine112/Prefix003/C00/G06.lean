/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3511 4096 105349 122880 4742170469 1000000000 43121132838140394394698599002)
    (Row.mk 105349 122880 13171 15360 4742170469 1000000000 5390598848420712165205535416)
    (Row.mk 13171 15360 35129 40960 4742170469 1000000000 14376149570389762080341716324)
    (Row.mk 35129 40960 52703 61440 47441400143 10000000000 21566053304778814502378750765)
    (Row.mk 52703 61440 21085 24576 47441400143 10000000000 8627152896507438245187987494)
    (Row.mk 21085 24576 8787 10240 47441400143 10000000000 3594951860842869689986717118) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C00
end
