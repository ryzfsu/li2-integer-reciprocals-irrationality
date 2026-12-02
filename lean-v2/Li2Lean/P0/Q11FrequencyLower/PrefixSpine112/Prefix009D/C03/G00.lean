/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1709 1024 205099 122880 3786028017 625000000 62082505885436254009770990417)
    (Row.mk 205099 122880 102559 61440 3786028017 625000000 31043042715944904434268693214)
    (Row.mk 102559 61440 68379 40960 3786028017 625000000 20696554989941360564431922729)
    (Row.mk 68379 40960 51289 30720 3786206739 625000000 15523311124810136459308148550)
    (Row.mk 51289 30720 41035 24576 3786206739 625000000 12419364804028134862061393850)
    (Row.mk 41035 24576 34199 20480 3786206739 625000000 10350067255420989963225264078) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
end
