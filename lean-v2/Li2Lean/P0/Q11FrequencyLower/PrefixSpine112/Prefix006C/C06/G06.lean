/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 26523 20480 159157 122880 60576247587 10000000000 53398199790256682147769398437)
    (Row.mk 159157 122880 19897 15360 60576247587 10000000000 6675225653631209712063094390)
    (Row.mk 19897 15360 10613 8192 60576247587 10000000000 3560360710296973464945796074)
    (Row.mk 10613 8192 79607 61440 30291909417 5000000000 26704508033237083151750536429)
    (Row.mk 79607 61440 159233 122880 30291909417 5000000000 53412621465111081264998353893)
    (Row.mk 159233 122880 13271 10240 30291909417 5000000000 4451352237530671391446110332) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C06
end
