/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 3513 2048 210799 122880 1218122021 200000000 63155994184045354428922814917)
    (Row.mk 210799 122880 105409 61440 1218122021 200000000 31579785619648888690818744874)
    (Row.mk 105409 61440 70279 40960 1218122021 200000000 21054382762152656199985505234)
    (Row.mk 70279 40960 26357 15360 30454896493 5000000000 7895840665690912855081939874)
    (Row.mk 26357 15360 42175 24576 30454896493 5000000000 12634060471301430909203345896)
    (Row.mk 42175 24576 35149 20480 30454896493 5000000000 10528979896566482973986629538) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C07
end
