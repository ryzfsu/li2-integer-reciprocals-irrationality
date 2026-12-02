/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 36099 20480 216613 122880 61314702701 10000000000 64250201857411599085363318356)
    (Row.mk 216613 122880 27079 15360 61314702701 10000000000 8031722062392354429770298149)
    (Row.mk 27079 15360 72217 40960 61314702701 10000000000 21419117044393419350380244280)
    (Row.mk 72217 40960 21667 12288 61318994943 10000000000 6426092575953714953753987624)
    (Row.mk 21667 12288 216689 122880 61318994943 10000000000 64264500378210792222469810512)
    (Row.mk 216689 122880 18059 10240 61318994943 10000000000 5355672915766872345249222854) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C04
end
