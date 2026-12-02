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

theorem g00 : chainSix packedCoefficients
    (Row.mk 2769 5120 13295 24576 6107394771 2000000000 7114496869841613352125949646)
    (Row.mk 13295 24576 33247 61440 6107394771 2000000000 17788105991536759947660633933)
    (Row.mk 33247 61440 22171 40960 6107394771 2000000000 11859979857219647144543779501)
    (Row.mk 22171 40960 16633 30720 30568887139 10000000000 8895916778744640346726491887)
    (Row.mk 16633 30720 66551 122880 30568887139 10000000000 35587394613046603631729004479)
    (Row.mk 66551 122880 2219 4096 30568887139 10000000000 1186370735529242863777185243) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
end
