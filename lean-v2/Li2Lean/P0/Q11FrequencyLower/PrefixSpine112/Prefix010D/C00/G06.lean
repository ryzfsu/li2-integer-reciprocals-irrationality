/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36403 20480 218437 122880 7681804283 1250000000 64593332598223219685123181359)
    (Row.mk 218437 122880 27307 15360 7681804283 1250000000 8074613313490019343088789666)
    (Row.mk 27307 15360 14565 8192 7681804283 1250000000 4306698694003540308772105254)
    (Row.mk 14565 8192 109247 61440 3072943869 500000000 32302027152311662333385303655)
    (Row.mk 109247 61440 218513 122880 3072943869 500000000 64607628191632069890893015574)
    (Row.mk 218513 122880 18211 10240 3072943869 500000000 5384266839256716255352117623) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
end
