/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1641 2560 78787 122880 36767887957 10000000000 37979099784714585293277386542)
    (Row.mk 78787 122880 39403 61440 36767887957 10000000000 18991400402958336930177754019)
    (Row.mk 39403 61440 5255 8192 36767887957 10000000000 2532433452660782898794651270)
    (Row.mk 5255 8192 19711 30720 3679433587 1000000000 9497550684177667054498423524)
    (Row.mk 19711 30720 78863 122880 3679433587 1000000000 37993903646324317782410410195)
    (Row.mk 78863 122880 13147 20480 3679433587 1000000000 6332934086460592924172603204) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C06
end
