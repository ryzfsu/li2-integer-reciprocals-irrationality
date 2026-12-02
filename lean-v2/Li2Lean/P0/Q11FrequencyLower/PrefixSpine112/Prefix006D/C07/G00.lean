/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6797 5120 163147 122880 3816478801 625000000 54155052203281454387854141998)
    (Row.mk 163147 122880 81583 61440 3816478801 625000000 27079327444485098811783186296)
    (Row.mk 81583 61440 10879 8192 3816478801 625000000 3610817170788289618275147637)
    (Row.mk 10879 8192 40801 30720 30534986567 5000000000 13541465055461613824684502500)
    (Row.mk 40801 30720 163223 122880 30534986567 5000000000 54169462869039090966190624959)
    (Row.mk 163223 122880 27207 20480 30534986567 5000000000 9028844250567468475850514022) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006D.C07
end
