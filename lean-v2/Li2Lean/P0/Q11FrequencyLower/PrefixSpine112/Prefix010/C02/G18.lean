/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34769 20480 208633 122880 30385592133 5000000000 62748156489896708213132515030)
    (Row.mk 208633 122880 52163 30720 30385592133 5000000000 15687933619188867446665467559)
    (Row.mk 52163 30720 69557 40960 30385592133 5000000000 20918437485121064199397229848)
    (Row.mk 69557 40960 20869 12288 30387297221 5000000000 6275889042572128786006089412)
    (Row.mk 20869 12288 208709 122880 30387297221 5000000000 62762468387831166459552738181)
    (Row.mk 208709 122880 8697 5120 30387297221 5000000000 2615251930903926623291221334) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C02
end
