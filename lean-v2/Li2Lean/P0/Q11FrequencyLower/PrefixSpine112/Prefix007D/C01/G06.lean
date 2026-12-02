/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 29183 20480 175117 122880 61888581863 10000000000 56422303118639116292903137324)
    (Row.mk 175117 122880 5473 3840 61888581863 10000000000 1763309318711511427887408157)
    (Row.mk 5473 3840 11677 8192 61888581863 10000000000 3761966217836586897053183375)
    (Row.mk 11677 8192 87587 61440 15472377553 2500000000 28216544162491299255285290339)
    (Row.mk 87587 61440 175193 122880 15472377553 2500000000 56436683371071919224687322118)
    (Row.mk 175193 122880 14601 10240 15472377553 2500000000 4703356533818244450567390868) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C01
end
