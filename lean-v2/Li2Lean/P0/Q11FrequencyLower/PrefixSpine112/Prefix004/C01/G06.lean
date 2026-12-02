/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20063 20480 120397 122880 52201036301 10000000000 46010765070948651972313107353)
    (Row.mk 120397 122880 3763 3840 52201036301 10000000000 1437950148196113505048674614)
    (Row.mk 3763 3840 8029 8192 52201036301 10000000000 3067869626178382403671544588)
    (Row.mk 8029 8192 60227 61440 52217562367 10000000000 23010842011076964346853754791)
    (Row.mk 60227 61440 120473 122880 52217562367 10000000000 46025323630715173519253287432)
    (Row.mk 120473 122880 10041 10240 52217562367 10000000000 3835746934863702697925246994) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C01
end
