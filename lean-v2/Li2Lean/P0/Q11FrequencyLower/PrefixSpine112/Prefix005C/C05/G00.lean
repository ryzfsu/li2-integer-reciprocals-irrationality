/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5999 5120 28799 24576 5801826507 1000000000 10103309525024012200210977666)
    (Row.mk 28799 24576 72007 61440 5801826507 1000000000 25260082339877043795628296533)
    (Row.mk 72007 61440 48011 40960 5801826507 1000000000 16841260572858647044559742316)
    (Row.mk 48011 40960 36013 30720 58029744473 10000000000 12631849685397254351097153601)
    (Row.mk 36013 30720 144071 122880 58029744473 10000000000 50531015748796711192328914792)
    (Row.mk 144071 122880 4803 4096 58029744473 10000000000 1684487758006747209989550267) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C05
end
