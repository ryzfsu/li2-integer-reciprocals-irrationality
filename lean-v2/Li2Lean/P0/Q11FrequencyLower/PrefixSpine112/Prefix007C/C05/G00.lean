/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 1443 1024 173179 122880 30918062913 5000000000 56055544932484646710958164978)
    (Row.mk 173179 122880 86599 61440 30918062913 5000000000 28029570590844412499842301955)
    (Row.mk 86599 61440 57739 40960 30918062913 5000000000 18687579139773329479739758726)
    (Row.mk 57739 40960 43309 30720 61838217119 10000000000 14016583411345090999406662280)
    (Row.mk 43309 30720 34651 24576 61838217119 10000000000 11213985971974435612894349057)
    (Row.mk 34651 24576 28879 20480 61838217119 10000000000 9345587677132942741835040650) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007C.C05
end
