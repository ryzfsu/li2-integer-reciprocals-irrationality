/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 811 1280 15575 24576 18171096491 5000000000 7560281359467311021688280286)
    (Row.mk 15575 24576 38947 61440 18171096491 5000000000 18902554808674596073434336576)
    (Row.mk 38947 61440 25971 40960 18171096491 5000000000 12602937466542566772485243567)
    (Row.mk 25971 40960 19483 30720 4546117461 1250000000 9453128786045791234790295141)
    (Row.mk 19483 30720 77951 122880 4546117461 1250000000 37816217851026666876390853686)
    (Row.mk 77951 122880 2599 4096 4546117461 1250000000 1260664017338976084709630676) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001.C04
end
