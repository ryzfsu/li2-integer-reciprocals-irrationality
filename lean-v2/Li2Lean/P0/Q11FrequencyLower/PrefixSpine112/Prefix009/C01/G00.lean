/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8051 5120 193243 122880 6028209657 1000000000 59847145414520621365105351034)
    (Row.mk 193243 122880 96631 61440 6028209657 1000000000 29925365289474951779119017082)
    (Row.mk 96631 61440 64427 40960 6028209657 1000000000 19951438577956417546425775325)
    (Row.mk 64427 40960 9665 6144 3014074121 500000000 2992895043964018869216177883)
    (Row.mk 9665 6144 193319 122880 3014074121 500000000 59861486015184986155586655866)
    (Row.mk 193319 122880 32223 20480 3014074121 500000000 9977511856930797816918798188) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C01
end
