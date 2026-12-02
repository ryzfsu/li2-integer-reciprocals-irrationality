/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1837 1280 176371 122880 483594171 78125000 56659554162817124704051145709)
    (Row.mk 176371 122880 17639 12288 483594171 78125000 5666314849855168403054504139)
    (Row.mk 17639 12288 58803 40960 483594171 78125000 18888914274359796373830774953)
    (Row.mk 58803 40960 44107 30720 61900110049 10000000000 14167584284100593091515757014)
    (Row.mk 44107 30720 176447 122880 61900110049 10000000000 56673931438522765605828250055)
    (Row.mk 176447 122880 29411 20480 61900110049 10000000000 9446254288240450022489667705) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C04
end
