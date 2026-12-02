/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16691 10240 200311 122880 30188078163 5000000000 61180184564922370857833761995)
    (Row.mk 200311 122880 20033 12288 30188078163 5000000000 6118376630614661367709038340)
    (Row.mk 20033 12288 66783 40960 30188078163 5000000000 20395782679489689765535287679)
    (Row.mk 66783 40960 12523 7680 60378019177 10000000000 3824433110118206305022018514)
    (Row.mk 12523 7680 200387 122880 60378019177 10000000000 61194511476414871222449102152)
    (Row.mk 200387 122880 33401 20480 60378019177 10000000000 10199682197006890457878921278) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C00
end
