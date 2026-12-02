/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6431 10240 77191 122880 36019742889 10000000000 37668080052068139490864908674)
    (Row.mk 77191 122880 7721 12288 36019742889 10000000000 3767178423793000620723460828)
    (Row.mk 7721 12288 25743 40960 36019742889 10000000000 12558496128551895464570233200)
    (Row.mk 25743 40960 1207 1920 9011679893 2500000000 588737382738381676114249092)
    (Row.mk 1207 1920 77267 122880 9011679893 2500000000 37682896566743471523052754954)
    (Row.mk 77267 122880 12881 20480 9011679893 2500000000 6281100100021342882714512474) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
end
