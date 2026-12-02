/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 17489 10240 209887 122880 60847991873 10000000000 62984285988440471639535425274)
    (Row.mk 209887 122880 104953 61440 60847991873 10000000000 31493931716871459327408373425)
    (Row.mk 104953 61440 13995 8192 60847991873 10000000000 4199429391392451598577198287)
    (Row.mk 13995 8192 26243 15360 60851569677 10000000000 7874377287484178446365005002)
    (Row.mk 26243 15360 209963 122880 60851569677 10000000000 62998595720704269072574652568)
    (Row.mk 209963 122880 34997 20480 60851569677 10000000000 10500362188896781300966105460) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
end
