/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 27967 20480 167821 122880 61514108543 10000000000 55040932287874377409049949852)
    (Row.mk 167821 122880 1049 768 61514108543 10000000000 344028324323556758558648851)
    (Row.mk 1049 768 55953 40960 61514108543 10000000000 18349377161146314182455012061)
    (Row.mk 55953 40960 83939 61440 1922459669 312500000 27525865531443179464917950544)
    (Row.mk 83939 61440 167897 122880 1922459669 312500000 55055330630113727868365072843)
    (Row.mk 167897 122880 13993 10240 1922459669 312500000 4588244182093620506621713856) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007B.C01
end
