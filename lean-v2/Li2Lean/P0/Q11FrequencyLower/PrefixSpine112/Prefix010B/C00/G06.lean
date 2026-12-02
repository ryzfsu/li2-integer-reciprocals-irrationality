/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 35187 20480 211141 122880 30464178059 5000000000 63220379941598352171726763156)
    (Row.mk 211141 122880 5279 3072 30464178059 5000000000 1580598921285017133573620735)
    (Row.mk 5279 3072 70393 40960 30464178059 5000000000 21075844584378494786077276324)
    (Row.mk 70393 40960 105599 61440 30466044631 5000000000 31615555323402059163674130163)
    (Row.mk 105599 61440 211217 122880 30466044631 5000000000 63234687532407956047190716879)
    (Row.mk 211217 122880 17603 10240 30466044631 5000000000 5269855367495697166823509500) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010B.C00
end
