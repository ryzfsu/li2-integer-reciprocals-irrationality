/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 14401 20480 17285 24576 40158407249 10000000000 7892804753883594152226436521)
    (Row.mk 17285 24576 21611 30720 40158407249 10000000000 9866927666355146615750467687)
    (Row.mk 21611 30720 28821 40960 40158407249 10000000000 13157132509419909202200079357)
    (Row.mk 28821 40960 43241 61440 40182614313 10000000000 19737542178972343160080580644)
    (Row.mk 43241 61440 86501 122880 40182614313 10000000000 39478771154484751177294388694)
    (Row.mk 86501 122880 721 1024 40182614313 10000000000 329020482649076726656026351) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
end
