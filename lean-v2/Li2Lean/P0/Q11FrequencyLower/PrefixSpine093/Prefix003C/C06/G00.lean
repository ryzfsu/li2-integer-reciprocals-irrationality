/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2401 2560 115267 122880 6333165297 1250000000 45027271363335450588797506866)
    (Row.mk 115267 122880 57643 61440 6333165297 1250000000 22515458436010789150051050547)
    (Row.mk 57643 61440 7687 8192 6333165297 1250000000 3002304157225301260415638171)
    (Row.mk 7687 8192 28831 30720 6335364097 1250000000 11259551955603673569279980964)
    (Row.mk 28831 30720 115343 122880 6335364097 1250000000 45041853264132524494211301754)
    (Row.mk 115343 122880 19227 20480 6335364097 1250000000 7507583113923071308540090899) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
end
