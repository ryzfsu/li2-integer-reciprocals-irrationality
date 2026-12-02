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

theorem g06 : chainSix packedCoefficients
    (Row.mk 14363 20480 86197 122880 40061424979 10000000000 39419778427248372451638570055)
    (Row.mk 86197 122880 10777 15360 40061424979 10000000000 4927933215242345639324411781)
    (Row.mk 10777 15360 5749 8192 40061424979 10000000000 2628476865556926652391658231)
    (Row.mk 5749 8192 43127 61440 40085693683 10000000000 19715420105751555692557412060)
    (Row.mk 43127 61440 86273 122880 40085693683 10000000000 39434527406395731256395677991)
    (Row.mk 86273 122880 7191 10240 40085693683 10000000000 3286517880670090597499261875) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C06
end
