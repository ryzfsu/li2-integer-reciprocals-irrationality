/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29867 20480 179221 122880 61844257429 10000000000 57198580451000808911362968972)
    (Row.mk 179221 122880 4481 3072 61844257429 10000000000 1430054328230958821447635086)
    (Row.mk 4481 3072 59753 40960 61844257429 10000000000 19068588598860959391184994417)
    (Row.mk 59753 40960 89639 61440 30920872287 5000000000 28604679226518218528557509947)
    (Row.mk 89639 61440 179297 122880 30920872287 5000000000 57212951098601081185701607693)
    (Row.mk 179297 122880 14943 10240 30920872287 5000000000 4768045311106571809575942799) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C02
end
