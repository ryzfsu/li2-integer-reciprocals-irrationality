/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21203 20480 127237 122880 54099618233 10000000000 47319731671572829562594527453)
    (Row.mk 127237 122880 15907 15360 54099618233 10000000000 5915420514771201870000768239)
    (Row.mk 15907 15360 8485 8192 54099618233 10000000000 3155133103035229405049464208)
    (Row.mk 8485 8192 63647 61440 10822944659 2000000000 23665314476826868603992949815)
    (Row.mk 63647 61440 127313 122880 10822944659 2000000000 47334261342549931271863824108)
    (Row.mk 127313 122880 10611 10240 10822944659 2000000000 3944824476018454149999348110) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C00
end
