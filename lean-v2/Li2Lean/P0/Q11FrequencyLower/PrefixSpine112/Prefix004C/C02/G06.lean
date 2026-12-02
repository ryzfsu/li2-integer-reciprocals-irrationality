/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 4271 4096 128149 122880 54339875661 10000000000 47494067484141421029982260833)
    (Row.mk 128149 122880 16021 15360 54339875661 10000000000 5937212376536074273184004213)
    (Row.mk 16021 15360 42729 40960 54339875661 10000000000 15833776840469621240100321903)
    (Row.mk 42729 40960 64103 61440 54354790829 10000000000 23752481005753296580078971474)
    (Row.mk 64103 61440 25645 24576 54354790829 10000000000 9501718696517228934742256983)
    (Row.mk 25645 24576 10687 10240 54354790829 10000000000 3959352077887656589428734288) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004C.C02
end
