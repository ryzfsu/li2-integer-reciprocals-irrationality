/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 11931 20480 14321 24576 33274603081 10000000000 7315469204435240445323320255)
    (Row.mk 14321 24576 8953 15360 33274603081 10000000000 4572632741000392924927579699)
    (Row.mk 8953 15360 23881 40960 33274603081 10000000000 12194925930726634058553038741)
    (Row.mk 23881 40960 35831 61440 33303718473 10000000000 18294246807359584158478246095)
    (Row.mk 35831 61440 71681 122880 33303718473 10000000000 36592209395633626288353288356)
    (Row.mk 71681 122880 1195 2048 33303718473 10000000000 609932085582265921018989597) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000C.C06
end
