/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26219 20480 157333 122880 60325132059 10000000000 53052014916074759291475867767)
    (Row.mk 157333 122880 19669 15360 60325132059 10000000000 6631952706607545936299438899)
    (Row.mk 19669 15360 52457 40960 60325132059 10000000000 17686409458664707508839923343)
    (Row.mk 52457 40960 15739 12288 60333234971 10000000000 5306283508547880818182381941)
    (Row.mk 15739 12288 157409 122880 60333234971 10000000000 53066441781317207470940285585)
    (Row.mk 157409 122880 13119 10240 60333234971 10000000000 4422504038626008553452262564) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
end
