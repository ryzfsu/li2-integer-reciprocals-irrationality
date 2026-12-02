/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1077 1280 103411 122880 46744651057 10000000000 42747887288271024794051072437)
    (Row.mk 103411 122880 10343 12288 46744651057 10000000000 4275154786489925410703241754)
    (Row.mk 10343 12288 34483 40960 46744651057 10000000000 14251736138478035215631459386)
    (Row.mk 34483 40960 25867 30720 46764770733 10000000000 10689717234970570227378398790)
    (Row.mk 25867 30720 103487 122880 46764770733 10000000000 42762529438250479048392368597)
    (Row.mk 103487 122880 17251 20480 46764770733 10000000000 7127698318424232812616996801) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C04
end
