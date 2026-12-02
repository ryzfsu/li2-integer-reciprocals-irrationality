/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 31159 20480 186973 122880 60601181383 10000000000 58663511227312052985150734203)
    (Row.mk 186973 122880 11687 7680 60601181383 10000000000 3666693726619436892857706274)
    (Row.mk 11687 7680 62337 40960 60601181383 10000000000 19556896004804234643287632415)
    (Row.mk 62337 40960 18703 12288 30297418453 5000000000 5867427639281904648892594339)
    (Row.mk 18703 12288 187049 122880 30297418453 5000000000 58677864761131870075889956415)
    (Row.mk 187049 122880 15589 10240 30297418453 5000000000 4890121093279418862124740704) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C03
end
