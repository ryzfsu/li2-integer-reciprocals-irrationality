/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7101 5120 170443 122880 30850463961 5000000000 55537563082422188140009581956)
    (Row.mk 170443 122880 85231 61440 30850463961 5000000000 27770580510843783633469055756)
    (Row.mk 85231 61440 56827 40960 30850463961 5000000000 18514919649684370195579700953)
    (Row.mk 56827 40960 8525 6144 2468175977 400000000 2777417843226056519762799852)
    (Row.mk 8525 6144 170519 122880 2468175977 400000000 55551954768093938381648126664)
    (Row.mk 170519 122880 28423 20480 2468175977 400000000 9259258776628974271432019642) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C07
end
