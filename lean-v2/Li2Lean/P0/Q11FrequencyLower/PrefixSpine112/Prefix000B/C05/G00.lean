/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2807 5120 67387 122880 3104290319 1000000000 35751359943808533127791334467)
    (Row.mk 67387 122880 33703 61440 3104290319 1000000000 17877542710089235976762178367)
    (Row.mk 33703 61440 4495 8192 3104290319 1000000000 2383920723462970530852837429)
    (Row.mk 4495 8192 16861 30720 971068919 312500000 8940634059780182621652345043)
    (Row.mk 16861 30720 67463 122880 971068919 312500000 35766261581720922881540957771)
    (Row.mk 67463 122880 11247 20480 971068919 312500000 5961664479959843755498493437) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000B.C05
end
