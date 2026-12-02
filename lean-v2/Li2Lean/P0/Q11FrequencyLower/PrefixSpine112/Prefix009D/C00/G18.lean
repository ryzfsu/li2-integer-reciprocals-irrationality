/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34009 20480 204073 122880 60526719587 10000000000 61889197684833078423492170537)
    (Row.mk 204073 122880 51023 30720 60526719587 10000000000 15473194423381336725158563059)
    (Row.mk 51023 30720 68037 40960 60526719587 10000000000 20632119231206086588915106514)
    (Row.mk 68037 40960 20413 12288 60529393581 10000000000 6189993768511330906018782234)
    (Row.mk 20413 12288 204149 122880 60529393581 10000000000 61903517668011986470592267045)
    (Row.mk 204149 122880 8507 5120 60529393581 10000000000 2579462401763157639123338385) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C00
end
