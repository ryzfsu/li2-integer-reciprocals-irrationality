/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2103 1280 201907 122880 1510836223 250000000 61481019944362869480022057643)
    (Row.mk 201907 122880 100963 61440 1510836223 250000000 30742300471625574037287592916)
    (Row.mk 100963 61440 13463 8192 1510836223 250000000 4099212128891177759279935563)
    (Row.mk 13463 8192 50491 30720 60435683993 10000000000 15372940728678489225419541974)
    (Row.mk 50491 30720 201983 122880 60435683993 10000000000 61495343887291551729088953201)
    (Row.mk 201983 122880 33667 20480 60435683993 10000000000 10249820808516997104651125324) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C04
end
