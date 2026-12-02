/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 24699 20480 148213 122880 58831747191 10000000000 51319151878568454151902430947)
    (Row.mk 148213 122880 18529 15360 58831747191 10000000000 6415345688057653307375020840)
    (Row.mk 18529 15360 49417 40960 58831747191 10000000000 17108793038424037274724763046)
    (Row.mk 49417 40960 14827 12288 29421115961 5000000000 5132999271100429552372176153)
    (Row.mk 14827 12288 148289 122880 29421115961 5000000000 51333606291660961923748261122)
    (Row.mk 148289 122880 12359 10240 29421115961 5000000000 4278101654770441206708155847) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005D.C06
end
