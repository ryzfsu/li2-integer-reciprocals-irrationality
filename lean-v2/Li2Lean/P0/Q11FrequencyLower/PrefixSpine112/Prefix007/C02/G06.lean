/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 5487 4096 164629 122880 15305366859 2500000000 54436023338557545971015805336)
    (Row.mk 164629 122880 20581 15360 15305366859 2500000000 6804953128848265815079153695)
    (Row.mk 20581 15360 54889 40960 15305366859 2500000000 18147742236792603263655633216)
    (Row.mk 54889 40960 82343 61440 30613635049 5000000000 27223414188667551794763395151)
    (Row.mk 82343 61440 32941 24576 30613635049 5000000000 10890086006332103010300636132)
    (Row.mk 32941 24576 13727 10240 30613635049 5000000000 4537835972779712553332900969) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix007.C02
end
