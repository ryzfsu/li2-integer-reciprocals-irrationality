/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 2485 4096 74569 122880 34757161651 10000000000 37156531532271042835895834935)
    (Row.mk 74569 122880 18647 30720 34757161651 10000000000 9290060272716881050671693495)
    (Row.mk 18647 30720 24869 40960 34757161651 10000000000 12387983536577035181644206856)
    (Row.mk 24869 40960 37313 61440 6957015069 2000000000 18583830044436841745326505272)
    (Row.mk 37313 61440 14929 24576 6957015069 2000000000 7434273905661429958331570929)
    (Row.mk 14929 24576 3111 5120 6957015069 2000000000 1548961622001807971921134179) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C04
end
