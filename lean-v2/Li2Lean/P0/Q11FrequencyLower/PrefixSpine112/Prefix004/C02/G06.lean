/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20139 20480 120853 122880 52332914737 10000000000 46098111417010597796647059633)
    (Row.mk 120853 122880 15109 15360 52332914737 10000000000 5762718823432458577342197418)
    (Row.mk 15109 15360 40297 40960 52332914737 10000000000 15368463245700194702682620723)
    (Row.mk 40297 40960 12091 12288 52349346491 10000000000 4610902886593827110816168245)
    (Row.mk 12091 12288 120929 122880 52349346491 10000000000 46112667973977654879232372879)
    (Row.mk 120929 122880 10079 10240 52349346491 10000000000 3843025588435304924885816494) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C02
end
