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

theorem g06 : chainSix packedCoefficients
    (Row.mk 11323 20480 67957 122880 31354341257 10000000000 35863104888661143715578944185)
    (Row.mk 67957 122880 8497 15360 31354341257 10000000000 4483353629119367560916903342)
    (Row.mk 8497 15360 4533 8192 31354341257 10000000000 2391370208870698584282863523)
    (Row.mk 4533 8192 34007 61440 15692647823 5000000000 17937138594495760031915508813)
    (Row.mk 34007 61440 68033 122880 15692647823 5000000000 35878001200761820026767527054)
    (Row.mk 68033 122880 5671 10240 15692647823 5000000000 2990143764032094035006568952) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C06
end
