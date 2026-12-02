/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 13271 10240 159271 122880 60591373083 10000000000 53419832222247801697620999904)
    (Row.mk 159271 122880 15929 12288 60591373083 10000000000 5342343758075302462149390789)
    (Row.mk 15929 12288 53103 40960 60591373083 10000000000 17809014308628811027853002658)
    (Row.mk 53103 40960 4979 3840 60598910291 10000000000 1669707758051585436173578437)
    (Row.mk 4979 3840 159347 122880 60598910291 10000000000 53434253576048633376626581601)
    (Row.mk 159347 122880 26561 20480 60598910291 10000000000 8906309813513806122264324697) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
end
