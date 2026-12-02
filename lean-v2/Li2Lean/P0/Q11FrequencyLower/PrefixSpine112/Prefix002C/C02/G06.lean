/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 16491 20480 19793 24576 2821010809 625000000 8378116023643885696553361771)
    (Row.mk 19793 24576 12373 15360 2821010809 625000000 5236780873769920177949065538)
    (Row.mk 12373 15360 33001 40960 2821010809 625000000 13965971278123677092143652440)
    (Row.mk 33001 40960 49511 61440 22578644773 5000000000 20950790325430858807712013625)
    (Row.mk 49511 61440 99041 122880 22578644773 5000000000 41905247439638697411764879085)
    (Row.mk 99041 122880 1651 2048 22578644773 5000000000 698481903345154083914745583) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C02
end
