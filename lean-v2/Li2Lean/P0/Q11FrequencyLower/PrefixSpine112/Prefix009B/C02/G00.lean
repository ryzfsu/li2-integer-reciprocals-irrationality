/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4111 2560 197347 122880 12060102521 2000000000 60621322904909001655206937242)
    (Row.mk 197347 122880 98683 61440 12060102521 2000000000 30312453027097979264912622879)
    (Row.mk 98683 61440 13159 8192 12060102521 2000000000 4041899279622178206610218746)
    (Row.mk 13159 8192 49351 30720 60301539429 10000000000 15158018081330191900914799695)
    (Row.mk 49351 30720 197423 122880 60301539429 10000000000 60635655447161863896218711186)
    (Row.mk 197423 122880 32907 20480 60301539429 10000000000 10106539759976263907038674684) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C02
end
