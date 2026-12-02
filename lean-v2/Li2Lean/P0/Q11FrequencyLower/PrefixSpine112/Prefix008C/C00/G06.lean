/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 30931 20480 37121 24576 759906683 125000000 11681023974406782987888576212)
    (Row.mk 37121 24576 23203 15360 759906683 125000000 7301088625316425276129730958)
    (Row.mk 23203 15360 61881 40960 759906683 125000000 19470766040932355568892990629)
    (Row.mk 61881 40960 92831 61440 949729067 156250000 29207943616416397193621416990)
    (Row.mk 92831 61440 185681 122880 949729067 156250000 58419476332640470736762514916)
    (Row.mk 185681 122880 3095 2048 949729067 156250000 973717757037033012876248502) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C00
end
