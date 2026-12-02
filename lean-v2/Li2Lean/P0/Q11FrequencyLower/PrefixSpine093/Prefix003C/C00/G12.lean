/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1879 2048 112759 122880 49879558117 10000000000 44545866070171839842239011525)
    (Row.mk 112759 122880 56389 61440 49879558117 10000000000 22274757287241571475183703703)
    (Row.mk 56389 61440 37599 40960 49879558117 10000000000 14851054351911524489955915267)
    (Row.mk 37599 40960 7051 7680 1559302281 312500000 2784800719620737255690588106)
    (Row.mk 7051 7680 22567 24576 1559302281 312500000 8912091989816094722642273233)
    (Row.mk 22567 24576 18809 20480 1559302281 312500000 7427351393531044490907590304) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C00
end
