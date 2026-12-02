/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 845 512 202819 122880 2418827071 400000000 61652898022890378507824078698)
    (Row.mk 202819 122880 101419 61440 2418827071 400000000 30828239301228290295566974736)
    (Row.mk 101419 61440 67619 40960 2418827071 400000000 20553353057774725432000612939)
    (Row.mk 67619 40960 50719 30720 60473105091 10000000000 15415909933873670226619460419)
    (Row.mk 50719 30720 40579 24576 60473105091 10000000000 12333444057793921870201256031)
    (Row.mk 40579 24576 33819 20480 60473105091 10000000000 10278466805625079367088511807) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C06
end
