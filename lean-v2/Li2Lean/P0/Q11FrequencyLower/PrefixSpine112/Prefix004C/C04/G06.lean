/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 21507 20480 129061 122880 27288545739 5000000000 47668359448066854395923670164)
    (Row.mk 129061 122880 3227 3072 27288545739 5000000000 1191799751695533589425590444)
    (Row.mk 3227 3072 43033 40960 27288545739 5000000000 15891873556252285624399808488)
    (Row.mk 43033 40960 64559 61440 27295908161 5000000000 23839625625438846636701467695)
    (Row.mk 64559 61440 129137 122880 27295908161 5000000000 47682881814188150435008172427)
    (Row.mk 129137 122880 10763 10240 27295908161 5000000000 3973876029891043723694599386) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C04
end
