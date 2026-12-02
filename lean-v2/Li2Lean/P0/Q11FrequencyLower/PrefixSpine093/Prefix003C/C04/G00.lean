/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1191 1280 22871 24576 2519112961 500000000 8970452116347147122058552147)
    (Row.mk 22871 24576 57187 61440 2519112961 500000000 22427953584293103007976585874)
    (Row.mk 57187 61440 38131 40960 2519112961 500000000 14953184577615373836590226662)
    (Row.mk 38131 40960 28603 30720 10080007979 2000000000 11215800068630247674638313983)
    (Row.mk 28603 30720 114431 122880 10080007979 2000000000 44866846793616320364154257948)
    (Row.mk 114431 122880 3815 4096 10080007979 2000000000 1495683109671253848808056666) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C04
end
