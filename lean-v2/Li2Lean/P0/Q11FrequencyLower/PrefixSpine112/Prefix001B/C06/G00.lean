/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1717 2560 16487 24576 38424679243 10000000000 7737805204293094954453585891)
    (Row.mk 16487 24576 41227 61440 38424679243 10000000000 19346360046689355840246241088)
    (Row.mk 41227 61440 27491 40960 38424679243 10000000000 12898804710031854840899755522)
    (Row.mk 27491 40960 20623 30720 38450006691 10000000000 9675027032906528021849236237)
    (Row.mk 20623 30720 82511 122880 38450006691 10000000000 38703802097980429219316823327)
    (Row.mk 82511 122880 2751 4096 38450006691 10000000000 1290249867638952894046208967) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C06
end
