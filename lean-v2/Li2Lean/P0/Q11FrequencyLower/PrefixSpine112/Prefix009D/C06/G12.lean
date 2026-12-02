/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17223 10240 41339 24576 60660149049 10000000000 12476631645809104152779819032)
    (Row.mk 41339 24576 103357 61440 60660149049 10000000000 31193368532491491779322724904)
    (Row.mk 103357 61440 68911 40960 60660149049 10000000000 20796771964174579681845954081)
    (Row.mk 68911 40960 6461 3840 60663272927 10000000000 1949809209739663502973262017)
    (Row.mk 6461 3840 206771 122880 60663272927 10000000000 62397473522420907243160738591)
    (Row.mk 206771 122880 6893 4096 60663272927 10000000000 2080035077492673623016942897) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
end
