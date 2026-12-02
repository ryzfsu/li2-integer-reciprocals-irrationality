/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 4289 5120 20591 24576 46583240963 10000000000 8532005120743017717907368649)
    (Row.mk 20591 24576 51487 61440 46583240963 10000000000 21331843404300470879973875633)
    (Row.mk 51487 61440 34331 40960 46583240963 10000000000 14222449329077291940419599508)
    (Row.mk 34331 40960 25753 30720 23301730641 5000000000 10667752284903662200202534534)
    (Row.mk 25753 30720 103031 122880 23301730641 5000000000 42674670265756016358356569520)
    (Row.mk 103031 122880 3435 4096 23301730641 5000000000 1422611045522091059570819872) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C03
end
