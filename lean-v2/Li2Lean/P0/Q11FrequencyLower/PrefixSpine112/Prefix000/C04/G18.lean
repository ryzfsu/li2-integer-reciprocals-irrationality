/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 10601 20480 12725 24576 28878553819 10000000000 7002563634174396146204952190)
    (Row.mk 12725 24576 15911 30720 28878553819 10000000000 8754138190373312151454688640)
    (Row.mk 15911 30720 21221 40960 28878553819 10000000000 11673429101542835985269988496)
    (Row.mk 21221 40960 31841 61440 903538661 312500000 17512010900146474401210776153)
    (Row.mk 31841 61440 63701 122880 903538661 312500000 35027756248501754496076876840)
    (Row.mk 63701 122880 531 1024 903538661 312500000 291929088743917514333008286) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C04
end
