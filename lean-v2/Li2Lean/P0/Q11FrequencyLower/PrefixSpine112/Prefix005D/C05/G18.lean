/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 24661 20480 29597 24576 11757934079 2000000000 10255157438061464114319409153)
    (Row.mk 29597 24576 37001 30720 11757934079 2000000000 12819850249357879873308268886)
    (Row.mk 37001 30720 49341 40960 11757934079 2000000000 17094338263145179014085163332)
    (Row.mk 49341 40960 74021 61440 58800210263 10000000000 25643314283161284721512778171)
    (Row.mk 74021 61440 148061 122880 58800210263 10000000000 51290242328095812005745607738)
    (Row.mk 148061 122880 617 512 58800210263 10000000000 213724400311493579694960345) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C05
end
