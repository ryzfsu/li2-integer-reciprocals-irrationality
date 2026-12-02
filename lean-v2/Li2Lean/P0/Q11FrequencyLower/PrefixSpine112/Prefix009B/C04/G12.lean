/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16539 10240 198487 122880 60324408629 10000000000 60836295721522235589578465634)
    (Row.mk 198487 122880 99253 61440 60324408629 10000000000 30419939162326406581448284001)
    (Row.mk 99253 61440 13235 8192 60324408629 10000000000 4056230727915320053465822124)
    (Row.mk 13235 8192 12409 7680 60325782791 10000000000 3802940218984674856083495024)
    (Row.mk 12409 7680 198563 122880 60325782791 10000000000 60850626079729402658777541396)
    (Row.mk 198563 122880 33097 20480 60325782791 10000000000 10142368107775869019268645455) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
end
