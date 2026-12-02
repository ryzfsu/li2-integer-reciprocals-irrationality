/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8141 10240 97711 122880 8933659807 2000000000 41648504895906317472959409730)
    (Row.mk 97711 122880 9773 12288 8933659807 2000000000 4165217361413823613241385475)
    (Row.mk 9773 12288 32583 40960 8933659807 2000000000 13885280768051874877788254143)
    (Row.mk 32583 40960 12221 15360 8937940781 2000000000 5207438870745742125279103203)
    (Row.mk 12221 15360 97787 122880 8937940781 2000000000 41663179599576624582673107577)
    (Row.mk 97787 122880 16301 20480 8937940781 2000000000 6944474700832522672801088732) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C07
end
