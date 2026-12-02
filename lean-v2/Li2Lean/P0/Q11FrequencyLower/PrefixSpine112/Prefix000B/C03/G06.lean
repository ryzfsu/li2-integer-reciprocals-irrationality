/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2219 4096 66589 122880 15300379953 5000000000 35594849473484819848903103060)
    (Row.mk 66589 122880 4163 7680 15300379953 5000000000 2224911052242713183196268401)
    (Row.mk 4163 7680 22209 40960 15300379953 5000000000 11867434717695752843824487983)
    (Row.mk 22209 40960 33323 61440 30632592517 10000000000 17803015712555277951765414060)
    (Row.mk 33323 61440 13333 24576 30632592517 10000000000 7121951730393498037300878590)
    (Row.mk 13333 24576 5557 10240 30632592517 10000000000 2967790486139353534044130245) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
end
