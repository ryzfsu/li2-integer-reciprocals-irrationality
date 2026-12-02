/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1747 1024 209659 122880 60833754343 10000000000 62941356007934574446937948757)
    (Row.mk 209659 122880 104839 61440 60833754343 10000000000 31472466775624327415255354881)
    (Row.mk 104839 61440 69899 40960 60833754343 10000000000 20982837028795813032432733538)
    (Row.mk 69899 40960 52429 30720 60837302619 10000000000 15738022153338080260261511488)
    (Row.mk 52429 30720 41947 24576 60837302619 10000000000 12591133226428938827100016982)
    (Row.mk 41947 24576 34959 20480 60837302619 10000000000 10493207273794325255749849444) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
end
