/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15513 10240 37235 24576 60702357663 10000000000 11702557868751955266000248934)
    (Row.mk 37235 24576 93097 61440 60702357663 10000000000 29258189084060535668417454647)
    (Row.mk 93097 61440 62071 40960 60702357663 10000000000 19506655660768972955882990841)
    (Row.mk 62071 40960 23279 15360 3793391819 625000000 7315444473289898859483662114)
    (Row.mk 23279 15360 186251 122880 3793391819 625000000 58527144580159758850473341367)
    (Row.mk 186251 122880 6209 4096 3793391819 625000000 1951024445461016460537860056) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008C.C01
end
