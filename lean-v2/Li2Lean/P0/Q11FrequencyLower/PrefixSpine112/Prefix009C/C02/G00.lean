/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4187 2560 40199 24576 1887482129 312500000 12261824330401684536867298318)
    (Row.mk 40199 24576 100507 61440 1887482129 312500000 30656351536875242680704393580)
    (Row.mk 100507 61440 67011 40960 1887482129 312500000 20438761495548934173732404071)
    (Row.mk 67011 40960 50263 30720 15100364049 2500000000 15329966472674731020577585862)
    (Row.mk 50263 30720 201071 122880 15100364049 2500000000 61323447285908399597457139399)
    (Row.mk 201071 122880 6703 4096 15100364049 2500000000 2044234289075892608451867159) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C02
end
