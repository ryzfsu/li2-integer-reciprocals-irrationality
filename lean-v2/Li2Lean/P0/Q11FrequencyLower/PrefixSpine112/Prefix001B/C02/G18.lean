/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 13489 20480 80953 122880 18880115337 5000000000 38400779137484698487655997820)
    (Row.mk 80953 122880 20243 30720 18880115337 5000000000 9601118996523994322033990795)
    (Row.mk 20243 30720 26997 40960 18880115337 5000000000 12802724266237470522582487466)
    (Row.mk 26997 40960 8101 12288 18893000171 5000000000 3841186957534439391061793664)
    (Row.mk 8101 12288 81029 122880 18893000171 5000000000 38415566316002312799369783761)
    (Row.mk 81029 122880 3377 5120 18893000171 5000000000 1600802625862356359049621648) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
end
