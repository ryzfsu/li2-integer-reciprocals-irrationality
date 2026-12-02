/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 15617 20480 93721 122880 1725469429 400000000 40877437075970270629064385110)
    (Row.mk 93721 122880 4687 6144 1725469429 400000000 2044055594435143200401945571)
    (Row.mk 4687 6144 31253 40960 1725469429 400000000 13628262223864719220022489587)
    (Row.mk 31253 40960 46889 61440 21579541639 5000000000 20444230712326098698813233518)
    (Row.mk 46889 61440 93797 122880 21579541639 5000000000 40892136147885026075752166368)
    (Row.mk 93797 122880 3909 5120 21579541639 5000000000 1703992118387528483059502787) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C06
end
