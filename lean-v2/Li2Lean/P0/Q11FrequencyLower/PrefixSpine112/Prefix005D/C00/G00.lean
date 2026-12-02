/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 757 640 145363 122880 58290133089 10000000000 50776935344369274995331529671)
    (Row.mk 145363 122880 72691 61440 58290133089 10000000000 25390275634573972962959531487)
    (Row.mk 72691 61440 48467 40960 58290133089 10000000000 16928055726118812712654865095)
    (Row.mk 48467 40960 7271 6144 58301295343 10000000000 2539389153599903862761127502)
    (Row.mk 7271 6144 145439 122880 58301295343 10000000000 50791398950076187940113493867)
    (Row.mk 145439 122880 24243 20480 58301295343 10000000000 8465835802099015649012748630) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C00
end
