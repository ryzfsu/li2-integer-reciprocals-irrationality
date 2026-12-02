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

theorem g06 : chainSix packedCoefficients
    (Row.mk 34427 20480 206581 122880 15163482067 2500000000 62361685037008935560058875916)
    (Row.mk 206581 122880 5165 3072 15163482067 2500000000 1559131598083925081226539738)
    (Row.mk 5165 3072 68873 40960 15163482067 2500000000 20789614267099895789664117355)
    (Row.mk 68873 40960 103319 61440 60657034163 10000000000 31186210835419217400856268313)
    (Row.mk 103319 61440 206657 122880 60657034163 10000000000 62376000531974692093622629555)
    (Row.mk 206657 122880 17223 10240 60657034163 10000000000 5198298282059158787980034171) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C06
end
