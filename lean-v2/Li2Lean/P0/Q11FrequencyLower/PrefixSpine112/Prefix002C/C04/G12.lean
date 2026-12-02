/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 8331 10240 99991 122880 45514285039 10000000000 42088551703574436664846359677)
    (Row.mk 99991 122880 10001 12288 45514285039 10000000000 4209221708854104317246986668)
    (Row.mk 10001 12288 33343 40960 45514285039 10000000000 14031960815389596002311195108)
    (Row.mk 33343 40960 6253 7680 11383792073 2500000000 2631221736029050741578820390)
    (Row.mk 6253 7680 100067 122880 11383792073 2500000000 42103213079436252904681532895)
    (Row.mk 100067 122880 16681 20480 11383792073 2500000000 7017813059181707790630172142) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002C.C04
end
