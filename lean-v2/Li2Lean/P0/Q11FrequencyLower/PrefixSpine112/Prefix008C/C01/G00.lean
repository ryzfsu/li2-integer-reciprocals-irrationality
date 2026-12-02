/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7747 5120 185947 122880 60736283799 10000000000 58469722657057307462539003282)
    (Row.mk 185947 122880 92983 61440 60736283799 10000000000 29236655801835076903542874364)
    (Row.mk 92983 61440 12399 8192 60736283799 10000000000 3898460036005670196962544541)
    (Row.mk 12399 8192 46501 30720 60727556103 10000000000 14620122366575970610695782245)
    (Row.mk 46501 30720 186023 122880 60727556103 10000000000 58484078382328519344107078895)
    (Row.mk 186023 122880 31007 20480 60727556103 10000000000 9747944548026806710723725437) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
end
