/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 17707 20480 106261 122880 11933836711 2500000000 43296685836695555941299691746)
    (Row.mk 106261 122880 2657 3072 11933836711 2500000000 1082508564323394801766716166)
    (Row.mk 2657 3072 35433 40960 11933836711 2500000000 14434666428020754223624466772)
    (Row.mk 35433 40960 53159 61440 47754844491 10000000000 21653827985040664617540265874)
    (Row.mk 53159 61440 106337 122880 47754844491 10000000000 43311312630999351064433533641)
    (Row.mk 106337 122880 8863 10240 47754844491 10000000000 3609580772235223772417910949) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix003.C02
end
