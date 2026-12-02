/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2617 5120 62827 122880 14191614837 5000000000 34855922282737258520795713346)
    (Row.mk 62827 122880 31423 61440 14191614837 5000000000 17429829440788194271822412428)
    (Row.mk 31423 61440 4191 8192 14191614837 5000000000 2324226362152363668035837116)
    (Row.mk 4191 8192 15721 30720 14209652333 5000000000 8716782983719982896590894812)
    (Row.mk 15721 30720 62903 122880 14209652333 5000000000 34870868389375285044647323107)
    (Row.mk 62903 122880 10487 20480 14209652333 5000000000 5812434132631162561903488556) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C03
end
