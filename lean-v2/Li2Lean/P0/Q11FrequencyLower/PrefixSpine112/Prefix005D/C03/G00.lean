/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6113 5120 146731 122880 29277166199 5000000000 51037242328412873034497866164)
    (Row.mk 146731 122880 14675 12288 29277166199 5000000000 5104085714058199690989838334)
    (Row.mk 14675 12288 48923 40960 29277166199 5000000000 17014823979139316887253406163)
    (Row.mk 48923 40960 36697 30720 58565172451 10000000000 12762021679730997897284171826)
    (Row.mk 36697 30720 146807 122880 58565172451 10000000000 51051701485103376054720226640)
    (Row.mk 146807 122880 24471 20480 58565172451 10000000000 8509219372659893247530608122) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C03
end
