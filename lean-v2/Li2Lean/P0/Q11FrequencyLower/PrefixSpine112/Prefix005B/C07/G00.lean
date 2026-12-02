/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1177 1024 141259 122880 57451970801 10000000000 49995524934772852215990986303)
    (Row.mk 141259 122880 70639 61440 57451970801 10000000000 24999572151160061211559868683)
    (Row.mk 70639 61440 47099 40960 57451970801 10000000000 16667587884518578100207504070)
    (Row.mk 47099 40960 35329 30720 28732035653 5000000000 12501595747120807413399275153)
    (Row.mk 35329 30720 28267 24576 28732035653 5000000000 10002000461421229849174338408)
    (Row.mk 28267 24576 23559 20480 28732035653 5000000000 8335603601571338800065531264) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C07
end
