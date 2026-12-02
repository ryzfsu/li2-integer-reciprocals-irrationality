/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7823 5120 187771 122880 2420842009 400000000 58814215295974185888294786627)
    (Row.mk 187771 122880 18779 12288 2420842009 400000000 5881780327207954736422655158)
    (Row.mk 18779 12288 62603 40960 2420842009 400000000 19607130412721700051963802057)
    (Row.mk 62603 40960 46957 30720 60515981501 10000000000 14706244798558169426380666558)
    (Row.mk 46957 30720 187847 122880 60515981501 10000000000 58828567140284113002948323859)
    (Row.mk 187847 122880 31311 20480 60515981501 10000000000 9805359179386873097622020158) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C05
end
