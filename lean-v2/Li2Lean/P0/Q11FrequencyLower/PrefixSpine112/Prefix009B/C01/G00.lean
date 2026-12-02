/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8203 5120 196891 122880 6029296673 1000000000 60535324572724706097577612946)
    (Row.mk 196891 122880 19691 12288 6029296673 1000000000 6053890794210516023681185734)
    (Row.mk 19691 12288 65643 40960 6029296673 1000000000 20180830434098773905646694368)
    (Row.mk 65643 40960 49237 30720 60293844003 10000000000 15136518663324955528962115047)
    (Row.mk 49237 30720 196967 122880 60293844003 10000000000 60549657995117292621010807161)
    (Row.mk 196967 122880 32831 20480 60293844003 10000000000 10092206887958394004934430472) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C01
end
