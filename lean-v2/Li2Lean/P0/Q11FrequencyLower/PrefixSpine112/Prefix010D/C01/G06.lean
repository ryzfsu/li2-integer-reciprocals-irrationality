/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36479 20480 218893 122880 61490103573 10000000000 64679104345827546850956906079)
    (Row.mk 218893 122880 6841 3840 61490103573 10000000000 2021333689822960613847545019)
    (Row.mk 6841 3840 72977 40960 61490103573 10000000000 21562083931769332577219973321)
    (Row.mk 72977 40960 21895 12288 30747291031 5000000000 6468982550874856972932943979)
    (Row.mk 21895 12288 218969 122880 30747291031 5000000000 64693399214657703970358221458)
    (Row.mk 218969 122880 18249 10240 30747291031 5000000000 5391414409419720709210332649) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
end
