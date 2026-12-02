/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14933 20480 89617 122880 41490751291 10000000000 40082964181315417586849478245)
    (Row.mk 89617 122880 22409 30720 41490751291 10000000000 10021661408374922863177160982)
    (Row.mk 22409 30720 5977 8192 41490751291 10000000000 2672688470268868017697786168)
    (Row.mk 5977 8192 44837 61440 41514120439 10000000000 20047004221462061283817552505)
    (Row.mk 44837 61440 89693 122880 41514120439 10000000000 40097689800181713624986721714)
    (Row.mk 89693 122880 1869 2560 41514120439 10000000000 835445231787802196419365789) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C05
end
