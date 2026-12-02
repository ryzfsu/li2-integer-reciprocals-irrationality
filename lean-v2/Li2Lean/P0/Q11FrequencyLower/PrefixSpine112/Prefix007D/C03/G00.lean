/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 7329 5120 35183 24576 1547452679 250000000 11314657347515518097694670307)
    (Row.mk 35183 24576 87967 61440 1547452679 250000000 28288440671458897552239711126)
    (Row.mk 87967 61440 58651 40960 1547452679 250000000 18860158645666601133845630242)
    (Row.mk 58651 40960 43993 30720 15474623423 2500000000 14146017629956440241181940869)
    (Row.mk 43993 30720 175991 122880 15474623423 2500000000 56587665091397812827245619750)
    (Row.mk 175991 122880 5867 4096 15474623423 2500000000 1886375321723936782352505093) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C03
end
