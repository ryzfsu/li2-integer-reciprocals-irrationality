/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 10269 10240 123247 122880 26506434903 5000000000 46556484617365543302675451715)
    (Row.mk 123247 122880 61633 61440 26506434903 5000000000 23280060602138463333802255199)
    (Row.mk 61633 61440 8219 8192 26506434903 5000000000 3104250518065911659110517525)
    (Row.mk 8219 8192 15413 15360 53028802123 10000000000 5820924289688190035384207581)
    (Row.mk 15413 15360 123323 122880 53028802123 10000000000 46571030843832193675701627342)
    (Row.mk 123323 122880 20557 20480 53028802123 10000000000 7762444558328904063268313698) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C07
end
