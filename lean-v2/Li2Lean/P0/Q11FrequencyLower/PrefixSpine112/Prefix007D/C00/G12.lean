/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 14563 10240 34955 24576 61882239421 10000000000 11271517946637981327158357869)
    (Row.mk 34955 24576 87397 61440 61882239421 10000000000 28180592508984645499354517679)
    (Row.mk 87397 61440 58271 40960 61882239421 10000000000 18788260097120242383070543600)
    (Row.mk 58271 40960 10927 7680 61883387463 10000000000 3523023472085399632309260136)
    (Row.mk 10927 7680 174851 122880 61883387463 10000000000 56371970803988470368775346027)
    (Row.mk 174851 122880 5829 4096 61883387463 10000000000 1879185534774304460298062797) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C00
end
