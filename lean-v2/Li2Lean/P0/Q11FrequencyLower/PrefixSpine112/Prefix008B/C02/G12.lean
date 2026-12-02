/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 15247 10240 182983 122880 61488277899 10000000000 57909720878389134675730884723)
    (Row.mk 182983 122880 91501 61440 61488277899 10000000000 28956655719589276146072046870)
    (Row.mk 91501 61440 61007 40960 61488277899 10000000000 19305633996490440617950974081)
    (Row.mk 61007 40960 143 96 1921196811 312500000 45250384788491715198868500)
    (Row.mk 143 96 183059 122880 1921196811 312500000 57924083058574724698211998507)
    (Row.mk 183059 122880 30513 20480 1921196811 312500000 9654612262898210116539688336) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix008B.C02
end
