/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17859 20480 107173 122880 48045832107 10000000000 43472180957502876346961515527)
    (Row.mk 107173 122880 13399 15360 48045832107 10000000000 5434479561927550558397275692)
    (Row.mk 13399 15360 35737 40960 48045832107 10000000000 14493164002842354223071280175)
    (Row.mk 35737 40960 10723 12288 48065132999 10000000000 4348314749682910830554136116)
    (Row.mk 10723 12288 107249 122880 48065132999 10000000000 43486802960332796582216275978)
    (Row.mk 107249 122880 8939 10240 48065132999 10000000000 3624204866587031713317866131) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C04
end
