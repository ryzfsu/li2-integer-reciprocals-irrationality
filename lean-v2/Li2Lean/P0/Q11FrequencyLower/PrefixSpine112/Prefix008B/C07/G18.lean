/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 30893 20480 185377 122880 15208583741 2500000000 58362049507294763301289865075)
    (Row.mk 185377 122880 46349 30720 15208583741 2500000000 14591409690180349793766678690)
    (Row.mk 46349 30720 12361 8192 15208583741 2500000000 3891281866926236279658591732)
    (Row.mk 12361 8192 92717 61440 60823517247 10000000000 29186408618406544976617930222)
    (Row.mk 92717 61440 185453 122880 60823517247 10000000000 58376406459481927572031527815)
    (Row.mk 185453 122880 483 320 60823517247 10000000000 152031238728911322142427278) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C07
end
