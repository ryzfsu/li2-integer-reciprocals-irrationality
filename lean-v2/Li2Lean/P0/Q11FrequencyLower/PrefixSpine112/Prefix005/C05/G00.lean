/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1139 1024 136699 122880 28221530889 5000000000 49126396577355244226165021783)
    (Row.mk 136699 122880 68359 61440 28221530889 5000000000 24565009982307476162035807459)
    (Row.mk 68359 61440 45579 40960 28221530889 5000000000 16377881111560641275554779355)
    (Row.mk 45579 40960 34189 30720 56456165669 10000000000 12284316671889990524639797520)
    (Row.mk 34189 30720 27355 24576 56456165669 10000000000 9828178004650573872916667928)
    (Row.mk 27355 24576 22799 20480 56456165669 10000000000 8190752223627407785034766225) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
end
