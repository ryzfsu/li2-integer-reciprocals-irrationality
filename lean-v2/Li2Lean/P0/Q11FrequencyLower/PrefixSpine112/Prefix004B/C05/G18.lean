/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 21013 20480 126097 122880 53795028951 10000000000 47101749501956118652623341223)
    (Row.mk 126097 122880 31529 30720 53795028951 10000000000 11776345777747178178216320471)
    (Row.mk 31529 30720 8409 8192 53795028951 10000000000 3140601113367669179740646371)
    (Row.mk 8409 8192 63077 61440 10762074177 2000000000 23556325135269803449061890877)
    (Row.mk 63077 61440 126173 122880 10762074177 2000000000 47116283821066932198208267496)
    (Row.mk 126173 122880 2629 2560 10762074177 2000000000 981664944835448417911712927) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C05
end
