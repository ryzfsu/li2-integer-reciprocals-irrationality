/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3883 2560 186403 122880 60670871907 10000000000 58555854564927382961737678658)
    (Row.mk 186403 122880 93211 61440 60670871907 10000000000 29279721633653377537921252979)
    (Row.mk 93211 61440 62147 40960 60670871907 10000000000 19521010653177704177818992540)
    (Row.mk 62147 40960 9323 6144 30331674353 5000000000 2928331032080416086211310984)
    (Row.mk 9323 6144 186479 122880 30331674353 5000000000 58570209313534248575090991822)
    (Row.mk 186479 122880 31083 20480 30331674353 5000000000 9762299662552126425072110827) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C02
end
