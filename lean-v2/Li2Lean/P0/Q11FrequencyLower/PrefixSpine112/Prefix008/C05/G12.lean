/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15057 10240 180703 122880 30878046651 5000000000 57478776797176740042448644749)
    (Row.mk 180703 122880 90361 61440 30878046651 5000000000 28741184315941066866613569685)
    (Row.mk 90361 61440 60247 40960 30878046651 5000000000 19161986818617675445862825068)
    (Row.mk 60247 40960 4519 3072 61751644827 10000000000 1437238806727285746534337572)
    (Row.mk 4519 3072 180779 122880 61751644827 10000000000 57493144071599355801621554361)
    (Row.mk 180779 122880 30133 20480 61751644827 10000000000 9582789310563135857788853515) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C05
end
