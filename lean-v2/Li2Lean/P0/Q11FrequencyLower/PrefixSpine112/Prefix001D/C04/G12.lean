/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 7419 10240 89047 122880 1289257983 312500000 39972505854719257792582553246)
    (Row.mk 89047 122880 44533 61440 1289257983 312500000 19988094130251161378801478984)
    (Row.mk 44533 61440 5939 8192 1289257983 312500000 2665324708958090324789716113)
    (Row.mk 5939 8192 5569 7680 10319942759 2500000000 2498972061020948232245732439)
    (Row.mk 5569 7680 89123 122880 10319942759 2500000000 39987235286402587546126354135)
    (Row.mk 89123 122880 14857 20480 10319942759 2500000000 6665152927430402215990099395) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001D.C04
end
