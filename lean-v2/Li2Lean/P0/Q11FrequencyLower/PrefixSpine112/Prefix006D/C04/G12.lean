/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13499 10240 162007 122880 6093345301 1000000000 53938867477376574957648448469)
    (Row.mk 162007 122880 81013 61440 6093345301 1000000000 26971235468926960517672276269)
    (Row.mk 81013 61440 10803 8192 6093345301 1000000000 3596404959022782703747554395)
    (Row.mk 10803 8192 10129 7680 15235035113 2500000000 3371854863740164771184936499)
    (Row.mk 10129 7680 162083 122880 15235035113 2500000000 53953281241359210497557671071)
    (Row.mk 162083 122880 27017 20480 15235035113 2500000000 8992814108315677406916490719) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C04
end
