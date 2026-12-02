/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5011 5120 120283 122880 1630248399 312500000 45988926603244124692990845136)
    (Row.mk 120283 122880 60151 61440 1630248399 312500000 22996283200118359072035683801)
    (Row.mk 60151 61440 40107 40960 1630248399 312500000 15332068725424203812491450510)
    (Row.mk 40107 40960 6017 6144 13046124609 2500000000 2299992296567838961107286991)
    (Row.mk 6017 6144 120359 122880 13046124609 2500000000 46003485665494194544041028256)
    (Row.mk 120359 122880 20063 20480 13046124609 2500000000 7667854229781638141130332643) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
end
