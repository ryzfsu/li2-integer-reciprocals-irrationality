/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11361 20480 13637 24576 1573897911 500000000 7181558341357254334877546172)
    (Row.mk 13637 24576 17051 30720 1573897911 500000000 8977878830431983836800235324)
    (Row.mk 17051 30720 22741 40960 1573897911 500000000 11971746297548697189938734200)
    (Row.mk 22741 40960 34121 61440 787719489 250000000 17959481209777215774706669866)
    (Row.mk 34121 61440 68261 122880 787719489 250000000 35922685902466640654797202119)
    (Row.mk 68261 122880 569 1024 787719489 250000000 299386744511636653496590180) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
end
