/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27739 20480 166453 122880 61396939681 10000000000 54781728524345662365634397823)
    (Row.mk 166453 122880 20809 15360 61396939681 10000000000 6848166126846549691948037214)
    (Row.mk 20809 15360 55497 40960 61396939681 10000000000 18262976497599983819642037210)
    (Row.mk 55497 40960 16651 12288 61402075213 10000000000 5479252995843076842759189350)
    (Row.mk 16651 12288 166529 122880 61402075213 10000000000 54796130411667292082674779033)
    (Row.mk 166529 122880 13879 10240 61402075213 10000000000 4566644237709330451220693413) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C06
end
