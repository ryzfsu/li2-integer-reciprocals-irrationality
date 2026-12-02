/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8773 5120 210571 122880 30445701531 5000000000 63113068889321362566679470185)
    (Row.mk 210571 122880 21059 12288 30445701531 5000000000 6311664604178791196031317983)
    (Row.mk 21059 12288 70203 40960 30445701531 5000000000 21040074395381902658221824114)
    (Row.mk 70203 40960 52657 30720 60895067059 10000000000 15780950080599032286881608837)
    (Row.mk 52657 30720 210647 122880 60895067059 10000000000 63127377450540553701100720400)
    (Row.mk 210647 122880 35111 20480 60895067059 10000000000 10521825761763393257016453586) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
end
