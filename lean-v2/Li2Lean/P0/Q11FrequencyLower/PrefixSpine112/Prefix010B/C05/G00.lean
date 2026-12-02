/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8887 5120 213307 122880 15268700311 2500000000 63628096023223904861462203640)
    (Row.mk 213307 122880 106663 61440 15268700311 2500000000 31815836011035572600027140051)
    (Row.mk 106663 61440 14223 8192 15268700311 2500000000 4242349867533662415131152673)
    (Row.mk 14223 8192 53341 30720 15269694247 2500000000 15909705999006652989784241297)
    (Row.mk 53341 30720 213383 122880 15269694247 2500000000 63642399971137506110721117194)
    (Row.mk 213383 122880 35567 20480 15269694247 2500000000 10607662656389825348864392469) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C05
end
