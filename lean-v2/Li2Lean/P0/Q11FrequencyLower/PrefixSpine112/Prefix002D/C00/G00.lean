/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 529 640 101587 122880 46094159443 10000000000 42396349413026529028969746996)
    (Row.mk 101587 122880 50803 61440 46094159443 10000000000 21200006263090712899505993775)
    (Row.mk 50803 61440 6775 8192 46094159443 10000000000 2826911707505902283115102039)
    (Row.mk 6775 8192 25411 30720 5764335471 1250000000 10601834668063696420344760452)
    (Row.mk 25411 30720 101663 122880 5764335471 1250000000 42411001705187108967002004446)
    (Row.mk 101663 122880 16947 20480 5764335471 1250000000 7069110785232071753915714419) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C00
end
