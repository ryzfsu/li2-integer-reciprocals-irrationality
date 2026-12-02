/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5391 5120 129403 122880 5466526173 1000000000 47733707727848254102590439249)
    (Row.mk 129403 122880 64711 61440 5466526173 1000000000 23868669004758918849008612702)
    (Row.mk 64711 61440 43147 40960 5466526173 1000000000 15913656090815207968313495045)
    (Row.mk 43147 40960 6473 6144 27339957533 5000000000 2387229925831794391192788838)
    (Row.mk 6473 6144 129479 122880 27339957533 5000000000 47748228742092903233071824402)
    (Row.mk 129479 122880 21583 20480 27339957533 5000000000 7958643158136823764871644961) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C05
end
