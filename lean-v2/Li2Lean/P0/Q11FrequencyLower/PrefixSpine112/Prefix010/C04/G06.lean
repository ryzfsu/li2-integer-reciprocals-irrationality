/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 34883 20480 209317 122880 6081262197 1000000000 62876958828714649058494171599)
    (Row.mk 209317 122880 26167 15360 6081262197 1000000000 7860067064927845453784984703)
    (Row.mk 26167 15360 13957 8192 6081262197 1000000000 4192274280128695931466232774)
    (Row.mk 13957 8192 104687 61440 60816125173 10000000000 31443845938119537326635013396)
    (Row.mk 104687 61440 209393 122880 60816125173 10000000000 62891269542350069922070070663)
    (Row.mk 209393 122880 17451 10240 60816125173 10000000000 5241237266688735308731091557) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
end
