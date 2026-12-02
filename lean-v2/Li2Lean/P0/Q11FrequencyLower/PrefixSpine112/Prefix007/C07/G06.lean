/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5563 4096 166909 122880 15359353731 2500000000 54868136877353622747295602926)
    (Row.mk 166909 122880 10433 7680 15359353731 2500000000 3429483566929582350048497519)
    (Row.mk 10433 7680 55649 40960 15359353731 2500000000 18291779084017438341819637830)
    (Row.mk 55649 40960 83483 61440 61442375797 10000000000 27439468710446521876748913260)
    (Row.mk 83483 61440 33397 24576 61442375797 10000000000 10976507515479586374289301664)
    (Row.mk 33397 24576 13917 10240 61442375797 10000000000 4573844810130783901706367147) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C07
end
