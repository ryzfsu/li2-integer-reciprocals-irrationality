/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 23179 20480 139093 122880 56982745977 10000000000 49582809205969554718571393667)
    (Row.mk 139093 122880 17389 15360 56982745977 10000000000 6198303807066154637505729715)
    (Row.mk 17389 15360 46377 40960 56982745977 10000000000 16530017230122190034675646649)
    (Row.mk 46377 40960 13915 12288 14248831861 2500000000 4959367290748521683109923150)
    (Row.mk 13915 12288 139169 122880 14248831861 2500000000 49597294107888839295130779377)
    (Row.mk 139169 122880 11599 10240 14248831861 2500000000 4133409607631758201973518184) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005B.C02
end
