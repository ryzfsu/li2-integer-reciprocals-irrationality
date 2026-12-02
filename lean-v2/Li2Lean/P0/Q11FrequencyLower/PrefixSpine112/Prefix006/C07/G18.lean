/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25421 20480 30509 24576 3724276453 625000000 10428534880890751157651282944)
    (Row.mk 30509 24576 38141 30720 3724276453 625000000 13036571168091485678848670430)
    (Row.mk 38141 30720 50861 40960 3724276453 625000000 17383298308633186310165589112)
    (Row.mk 50861 40960 76301 61440 59597824697 10000000000 26076752582528795221486116209)
    (Row.mk 76301 61440 152621 122880 59597824697 10000000000 52157115389843022423593565451)
    (Row.mk 152621 122880 159 128 59597824697 10000000000 54334089166936290838327744) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C07
end
