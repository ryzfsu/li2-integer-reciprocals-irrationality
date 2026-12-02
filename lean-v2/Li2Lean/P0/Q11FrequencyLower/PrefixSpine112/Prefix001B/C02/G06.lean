/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 13451 20480 16145 24576 37656978381 10000000000 7671282828552594403457751423)
    (Row.mk 16145 24576 10093 15360 37656978381 10000000000 4795013928015562801236181634)
    (Row.mk 10093 15360 26921 40960 37656978381 10000000000 12787936223122052199754034630)
    (Row.mk 26921 40960 40391 61440 2355176097 625000000 19183752939249188274782999731)
    (Row.mk 40391 61440 80801 122880 2355176097 625000000 38371203051531600098508394322)
    (Row.mk 80801 122880 1347 2048 2355176097 625000000 639581669807937682657175230) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001B.C02
end
