/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18581 20480 22301 24576 49477999201 10000000000 8861002702942271603850545686)
    (Row.mk 22301 24576 27881 30720 49477999201 10000000000 11077165888398587931281928035)
    (Row.mk 27881 30720 37181 40960 49477999201 10000000000 14770771189679793877602697821)
    (Row.mk 37181 40960 55781 61440 49496377891 10000000000 22157981780526119518324243218)
    (Row.mk 55781 61440 111581 122880 49496377891 10000000000 44319613529638713286036542335)
    (Row.mk 111581 122880 465 512 49496377891 10000000000 184680264478352465775934941) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C05
end
