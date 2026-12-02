/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 36517 20480 219121 122880 30754021799 5000000000 64721988590948726914432086723)
    (Row.mk 219121 122880 10957 6144 30754021799 5000000000 3236278111456552523373839690)
    (Row.mk 10957 6144 73053 40960 30754021799 5000000000 21576378619931468101435079797)
    (Row.mk 73053 40960 109589 61440 61512539429 10000000000 32366354741470016850247613046)
    (Row.mk 109589 61440 219197 122880 61512539429 10000000000 64736283098569183654034480063)
    (Row.mk 219197 122880 4567 2560 61512539429 10000000000 1348747014722564560112473147) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010D.C01
end
