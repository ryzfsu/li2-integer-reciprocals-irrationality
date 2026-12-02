/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 6203 10240 14891 24576 17350634853 5000000000 7426854669126885580465088787)
    (Row.mk 14891 24576 37237 61440 17350634853 5000000000 18568991571439205997752510874)
    (Row.mk 37237 61440 24831 40960 17350634853 5000000000 12380564300106004584018682694)
    (Row.mk 24831 40960 4657 7680 34729226453 10000000000 2321587663622822444444156587)
    (Row.mk 4657 7680 74531 122880 34729226453 10000000000 37149112295831769120180669828)
    (Row.mk 74531 122880 2485 4096 34729226453 10000000000 1238427397797658664592297029) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
end
