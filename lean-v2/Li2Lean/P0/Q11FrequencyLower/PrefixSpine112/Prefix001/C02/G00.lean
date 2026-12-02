/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1603 2560 76963 122880 4488955211 1250000000 37623626843002996479605936044)
    (Row.mk 76963 122880 38491 61440 4488955211 1250000000 18813665743689019916801410616)
    (Row.mk 38491 61440 25667 40960 4488955211 1250000000 12543678697827191728649280749)
    (Row.mk 25667 40960 3851 6144 35938696229 10000000000 1881737033066245219853722386)
    (Row.mk 3851 6144 77039 122880 35938696229 10000000000 37638445190919324761169283939)
    (Row.mk 77039 122880 12843 20480 35938696229 10000000000 6273691613712688168088991858) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C02
end
