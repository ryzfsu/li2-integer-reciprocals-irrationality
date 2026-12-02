/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 28841 20480 34613 24576 61831848847 10000000000 11206793438820296399018317705)
    (Row.mk 34613 24576 43271 30720 61831848847 10000000000 14009390878197637032065814652)
    (Row.mk 43271 30720 57701 40960 61831848847 10000000000 18680386606631075148237590849)
    (Row.mk 57701 40960 86561 61440 30917001507 5000000000 28022378057705872193748823899)
    (Row.mk 86561 61440 173141 122880 30917001507 5000000000 56048352399348334820033753963)
    (Row.mk 173141 122880 1443 1024 30917001507 5000000000 467099572264210216885715582) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C04
end
