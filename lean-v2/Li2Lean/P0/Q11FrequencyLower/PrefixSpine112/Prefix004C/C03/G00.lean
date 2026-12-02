/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5353 5120 128491 122880 850456069 156250000 47559432083230772935124256985)
    (Row.mk 128491 122880 12851 12288 850456069 156250000 4756306326956019465849348053)
    (Row.mk 12851 12288 42843 40960 850456069 156250000 15855564812313683012032546801)
    (Row.mk 42843 40960 32137 30720 54444032259 10000000000 11892581396344418812265904124)
    (Row.mk 32137 30720 128567 122880 54444032259 10000000000 47573956714874411131107578043)
    (Row.mk 128567 122880 21431 20480 54444032259 10000000000 7929597970905932194844404928) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C03
end
