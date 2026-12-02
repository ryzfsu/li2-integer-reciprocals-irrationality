/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 11133 20480 66817 122880 30727852587 10000000000 35639574842534334856898848014)
    (Row.mk 66817 122880 16709 30720 30727852587 10000000000 8910825415882853847718622972)
    (Row.mk 16709 30720 4457 8192 30727852587 10000000000 2376468562633577911738291481)
    (Row.mk 4457 8192 33437 61440 30759527771 10000000000 17825377585232607407721224413)
    (Row.mk 33437 61440 66893 122880 30759527771 10000000000 35654481856430167837890733981)
    (Row.mk 66893 122880 697 1280 30759527771 10000000000 371439671848048288558869652) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C03
end
