/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25231 20480 30281 24576 11879463191 2000000000 10385206380701085648602953315)
    (Row.mk 30281 24576 1183 960 11879463191 2000000000 405700336247094930729577747)
    (Row.mk 1183 960 50481 40960 11879463191 2000000000 17311084720397198892141885575)
    (Row.mk 50481 40960 75731 61440 59407009697 10000000000 25968432634099400875429009745)
    (Row.mk 75731 61440 151481 122880 59407009697 10000000000 51940476360652802378624180923)
    (Row.mk 151481 122880 2525 2048 59407009697 10000000000 865734790642610562086476767) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C05
end
