/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 22571 20480 27089 24576 11230332611 2000000000 9777442962694770525393385809)
    (Row.mk 27089 24576 16933 15360 11230332611 2000000000 6111354917990114252503338533)
    (Row.mk 16933 15360 45161 40960 11230332611 2000000000 16298154618973891593772649545)
    (Row.mk 45161 40960 67751 61440 28082518663 5000000000 24449044176240007235039086623)
    (Row.mk 67751 61440 135521 122880 28082518663 5000000000 48901712830599811476697699215)
    (Row.mk 135521 122880 2259 2048 28082518663 5000000000 815088954854749050386109990) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C02
end
