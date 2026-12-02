/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29943 20480 179677 122880 61822325457 10000000000 57284801726376835550188239487)
    (Row.mk 179677 122880 11231 7680 61822325457 10000000000 3580524633984205319324155891)
    (Row.mk 11231 7680 11981 8192 61822325457 10000000000 3819465770018255010774019436)
    (Row.mk 11981 8192 89867 61440 30909640599 5000000000 28647789472979247715960059601)
    (Row.mk 89867 61440 179753 122880 30909640599 5000000000 57299171330803335126895818695)
    (Row.mk 179753 122880 14981 10240 30909640599 5000000000 4775230308734198577983559485) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008.C03
end
