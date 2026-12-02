/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 32223 20480 193357 122880 30140448377 5000000000 59868656258481487156910967651)
    (Row.mk 193357 122880 6043 3840 30140448377 5000000000 1871007542683649813846237370)
    (Row.mk 6043 3840 12893 8192 30140448377 5000000000 3991721764251494284528865204)
    (Row.mk 12893 8192 96707 61440 60280339349 10000000000 29939705776085027063063888734)
    (Row.mk 96707 61440 193433 122880 60280339349 10000000000 59882996631071419499189427810)
    (Row.mk 193433 122880 16121 10240 60280339349 10000000000 4990548475039851321303208213) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
end
