/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1271 2048 76279 122880 4448181229 1250000000 37490234060957472832937692417)
    (Row.mk 76279 122880 38149 61440 4448181229 1250000000 18746970045336279700330224608)
    (Row.mk 38149 61440 25439 40960 4448181229 1250000000 12499215360568736607676236003)
    (Row.mk 25439 40960 4771 7680 35612741789 10000000000 2343834502129368245688774452)
    (Row.mk 4771 7680 15271 24576 35612741789 10000000000 7501011589555013780667235188)
    (Row.mk 15271 24576 12729 20480 35612741789 10000000000 6251460637138866544802655915) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C00
end
