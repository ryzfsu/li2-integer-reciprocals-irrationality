/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8317 5120 199627 122880 60354927027 10000000000 61051235939042009423106772272)
    (Row.mk 199627 122880 99823 61440 60354927027 10000000000 30527409000887393915548760015)
    (Row.mk 99823 61440 13311 8192 60354927027 10000000000 4070560003703283858597083354)
    (Row.mk 13311 8192 49921 30720 60356615311 10000000000 15265495525091749029821483248)
    (Row.mk 49921 30720 199703 122880 60356615311 10000000000 61065564136229578730831930540)
    (Row.mk 199703 122880 33287 20480 60356615311 10000000000 10178191027189763586432325605) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C07
end
