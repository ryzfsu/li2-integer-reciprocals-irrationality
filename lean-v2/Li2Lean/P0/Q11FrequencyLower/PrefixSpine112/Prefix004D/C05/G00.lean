/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5543 5120 133051 122880 55578936279 10000000000 48430383051906815693740131916)
    (Row.mk 133051 122880 13307 12288 55578936279 10000000000 4843400981203210758383751592)
    (Row.mk 13307 12288 44363 40960 55578936279 10000000000 16145878851404255841950609000)
    (Row.mk 44363 40960 33277 30720 11118564299 2000000000 12110315819613206500554694784)
    (Row.mk 33277 30720 133127 122880 11118564299 2000000000 48444889984756312268505089568)
    (Row.mk 133127 122880 22191 20480 11118564299 2000000000 8074752778854542392313766324) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004D.C05
end
