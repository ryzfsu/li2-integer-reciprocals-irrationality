/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15209 10240 182527 122880 1539011257 250000000 57823544265364641940105231276)
    (Row.mk 182527 122880 91273 61440 1539011257 250000000 28913567539330258494116088032)
    (Row.mk 91273 61440 12171 8192 1539011257 250000000 3855381725427516427422291302)
    (Row.mk 12171 8192 22823 15360 7694012861 1250000000 7229289584202911762899842587)
    (Row.mk 22823 15360 182603 122880 7694012861 1250000000 57837907455294123464144147611)
    (Row.mk 182603 122880 30437 20480 7694012861 1250000000 9640249704404532900196354582) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C01
end
