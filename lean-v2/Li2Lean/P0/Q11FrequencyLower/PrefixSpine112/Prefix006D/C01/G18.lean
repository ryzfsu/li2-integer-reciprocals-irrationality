/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26789 20480 160753 122880 60781728941 10000000000 53701010234973477956348558627)
    (Row.mk 160753 122880 40193 30720 60781728941 10000000000 13426153639637484292197061457)
    (Row.mk 40193 30720 53597 40960 60781728941 10000000000 17902739622987837813747901016)
    (Row.mk 53597 40960 16081 12288 60788814057 10000000000 5371182316621685664370201604)
    (Row.mk 16081 12288 160829 122880 60788814057 10000000000 53715427450312615925252694962)
    (Row.mk 160829 122880 3351 2560 60788814057 10000000000 1119146494192779994048666834) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C01
end
