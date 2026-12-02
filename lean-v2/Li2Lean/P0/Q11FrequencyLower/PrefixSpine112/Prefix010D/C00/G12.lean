/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 18211 10240 218551 122880 61463324977 10000000000 64614775942970154666784394980)
    (Row.mk 218551 122880 21857 12288 61463324977 10000000000 6461834980730200289840552812)
    (Row.mk 21857 12288 72863 40960 61463324977 10000000000 21540641221359131226274092698)
    (Row.mk 72863 40960 13663 7680 7683472127 1250000000 4039093594581098790484058334)
    (Row.mk 13663 7680 218627 122880 7683472127 1250000000 64629071354963817164939492809)
    (Row.mk 218627 122880 36441 20480 7683472127 1250000000 10772107531512892718384421370) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C00
end
