/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1571 1280 30167 24576 59299585033 10000000000 10363538206932342307697155372)
    (Row.mk 30167 24576 75427 61440 59299585033 10000000000 25910651304489582835499028694)
    (Row.mk 75427 61440 50291 40960 59299585033 10000000000 17274971389548612055180847024)
    (Row.mk 50291 40960 37723 30720 11861884573 2000000000 12957131428416196436858912171)
    (Row.mk 37723 30720 150911 122880 11861884573 2000000000 51832137244039076275958928675)
    (Row.mk 150911 122880 5031 4096 11861884573 2000000000 1727858291992392291488980135) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C04
end
