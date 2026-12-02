/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35643 20480 213877 122880 12222965091 2000000000 63735372551698487908807223947)
    (Row.mk 213877 122880 26737 15360 12222965091 2000000000 7967368539215164919738127547)
    (Row.mk 26737 15360 14261 8192 12222965091 2000000000 4249501604524706043083157384)
    (Row.mk 14261 8192 106967 61440 61118860121 10000000000 31873049907073813372516157842)
    (Row.mk 106967 61440 213953 122880 61118860121 10000000000 63749675552553752325268499448)
    (Row.mk 213953 122880 17831 10240 61118860121 10000000000 5312770940257524313155074149) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C06
end
