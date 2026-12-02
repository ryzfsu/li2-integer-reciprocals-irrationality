/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 35833 20480 215017 122880 239049207 39062500 63949904382061489052118820187)
    (Row.mk 215017 122880 53759 30720 239049207 39062500 15988369918501419770068011933)
    (Row.mk 53759 30720 14337 8192 239049207 39062500 4263803663877018587102797650)
    (Row.mk 14337 8192 107537 61440 956261623 156250000 31980315117255797670824593287)
    (Row.mk 107537 61440 215093 122880 956261623 156250000 63964205503075935501221874317)
    (Row.mk 215093 122880 8963 5120 956261623 156250000 2665324198493733575244991383) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010C.C00
end
