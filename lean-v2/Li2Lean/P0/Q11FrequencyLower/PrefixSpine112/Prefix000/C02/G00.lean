/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1299 2560 62371 122880 28089542477 10000000000 34766229431227351091940258109)
    (Row.mk 62371 122880 6239 12288 28089542477 10000000000 3476996718984792647091895548)
    (Row.mk 6239 12288 20803 40960 28089542477 10000000000 11591234966655003846583331756)
    (Row.mk 20803 40960 15607 30720 14063408257 5000000000 8694360640398561263757966239)
    (Row.mk 15607 30720 62447 122880 14063408257 5000000000 34781180174751258848231336361)
    (Row.mk 62447 122880 10411 20480 14063408257 5000000000 5797486289908612971603646151) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C02
end
