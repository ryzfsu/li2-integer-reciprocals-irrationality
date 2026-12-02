/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1 2 61459 122880 27435768107 10000000000 34586759669074609021067114589)
    (Row.mk 61459 122880 30739 61440 27435768107 10000000000 17295249887195310523675747824)
    (Row.mk 30739 61440 20499 40960 27435768107 10000000000 11531413276814753534947141571)
    (Row.mk 20499 40960 15379 30720 6872299681 2500000000 8649494959312875885645214796)
    (Row.mk 15379 30720 12307 24576 6872299681 2500000000 6920343958965663718430886347)
    (Row.mk 12307 24576 10259 20480 6872299681 2500000000 5767576617198444561960130177) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C00
end
