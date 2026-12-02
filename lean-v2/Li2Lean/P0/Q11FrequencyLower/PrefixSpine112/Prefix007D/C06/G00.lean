/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 3693 2560 177283 122880 6189569359 1000000000 56832069673519949637908783116)
    (Row.mk 177283 122880 88651 61440 6189569359 1000000000 28417831736860701928551238857)
    (Row.mk 88651 61440 59107 40960 6189569359 1000000000 18946419087605914630604094942)
    (Row.mk 59107 40960 8867 6144 7736879339 1250000000 2842142552040553802293369804)
    (Row.mk 8867 6144 177359 122880 7736879339 1250000000 56846444807703506083956329904)
    (Row.mk 177359 122880 29563 20480 7736879339 1250000000 9475006427249523205300242125) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007D.C06
end
