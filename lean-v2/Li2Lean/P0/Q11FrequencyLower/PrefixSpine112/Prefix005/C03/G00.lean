/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5657 5120 135787 122880 56231724901 10000000000 48952453695399108532534912715)
    (Row.mk 135787 122880 67903 61440 56231724901 10000000000 24478038956202689351852249201)
    (Row.mk 67903 61440 9055 8192 56231724901 10000000000 3263980140802333455989572347)
    (Row.mk 9055 8192 33961 30720 28122512813 5000000000 12240831573572959132288928905)
    (Row.mk 33961 30720 135863 122880 28122512813 5000000000 48966950459179740199010798393)
    (Row.mk 135863 122880 22647 20480 28122512813 5000000000 8161762434450428186064723787) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C03
end
