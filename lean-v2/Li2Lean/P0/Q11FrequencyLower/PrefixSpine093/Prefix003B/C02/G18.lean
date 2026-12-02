/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 18353 20480 110137 122880 24516649093 5000000000 44042148742372609997474802092)
    (Row.mk 110137 122880 27539 30720 24516649093 5000000000 11011450121033904480606984845)
    (Row.mk 27539 30720 7345 8192 24516649093 5000000000 2936630146802568203550159702)
    (Row.mk 7345 8192 55097 61440 49051966133 10000000000 22026551948043629467692666218)
    (Row.mk 55097 61440 110213 122880 49051966133 10000000000 44056755566287757108276035790)
    (Row.mk 110213 122880 4593 5120 49051966133 10000000000 1835850300526914462760387428) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003B.C02
end
