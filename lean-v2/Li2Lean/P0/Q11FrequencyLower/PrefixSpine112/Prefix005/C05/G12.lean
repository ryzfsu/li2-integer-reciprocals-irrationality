/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 11409 10240 136927 122880 56495403277 10000000000 49169876090587302473502113254)
    (Row.mk 136927 122880 68473 61440 56495403277 10000000000 24586749635892471476582711006)
    (Row.mk 68473 61440 9131 8192 56495403277 10000000000 3278474829055694138807245244)
    (Row.mk 9131 8192 17123 15360 56508457787 10000000000 6147593197842812447005873516)
    (Row.mk 17123 15360 137003 122880 56508457787 10000000000 49184368712509994016095071080)
    (Row.mk 137003 122880 22837 20480 56508457787 10000000000 8197998637523613808199722560) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005.C05
end
