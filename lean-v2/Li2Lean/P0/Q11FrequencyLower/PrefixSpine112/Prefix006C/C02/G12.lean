/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13119 10240 157447 122880 15085330403 2500000000 53073655132066275174035544424)
    (Row.mk 157447 122880 78733 61440 15085330403 2500000000 26538630893491252891488710415)
    (Row.mk 78733 61440 10499 8192 15085330403 2500000000 3538724561884238294412874882)
    (Row.mk 10499 8192 2461 1920 30174695991 5000000000 829444922748629066494044288)
    (Row.mk 2461 1920 157523 122880 30174695991 5000000000 53088081669931341717453914004)
    (Row.mk 157523 122880 26257 20480 30174695991 5000000000 8848614711720599408738020339) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
end
