/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 1081 2048 64879 122880 29625265209 10000000000 35259199984708213087439311370)
    (Row.mk 64879 122880 32449 61440 29625265209 10000000000 17631465736766468602367330577)
    (Row.mk 32449 61440 21639 40960 29625265209 10000000000 11755554305286685060863086763)
    (Row.mk 21639 40960 8117 15360 14829246431 5000000000 4408799288963040588384698459)
    (Row.mk 8117 15360 12991 24576 14829246431 5000000000 7054825132216099407207583101)
    (Row.mk 12991 24576 10829 20480 14829246431 5000000000 5879642827333886167111044780) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
end
