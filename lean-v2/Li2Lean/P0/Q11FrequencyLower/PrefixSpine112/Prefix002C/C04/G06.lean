/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16643 20480 99877 122880 45472479831 10000000000 42066558819258503144775513202)
    (Row.mk 99877 122880 12487 15360 45472479831 10000000000 5258778046051047087828882694)
    (Row.mk 12487 15360 6661 8192 45472479831 10000000000 2804925992678432733661375703)
    (Row.mk 6661 8192 49967 61440 45493388893 10000000000 21038777692285001005828913209)
    (Row.mk 49967 61440 99953 122880 45493388893 10000000000 42081220851596063136137721894)
    (Row.mk 99953 122880 8331 10240 45493388893 10000000000 3507073857605152103841041357) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
end
