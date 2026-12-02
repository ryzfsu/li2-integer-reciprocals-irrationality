/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3207 4096 96229 122880 11026780493 2500000000 41362257327929143902345977855)
    (Row.mk 96229 122880 12031 15360 11026780493 2500000000 5170741033760344282799182782)
    (Row.mk 12031 15360 32089 40960 11026780493 2500000000 13789866394477350820176404837)
    (Row.mk 32089 40960 48143 61440 11032218043 2500000000 20686635033992352815333934479)
    (Row.mk 48143 61440 19261 24576 11032218043 2500000000 8275388184749675625146924176)
    (Row.mk 19261 24576 8027 10240 11032218043 2500000000 3448384312560894293246005565) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002B.C04
end
