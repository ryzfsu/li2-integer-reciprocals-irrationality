/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 3055 4096 91669 122880 21161474447 5000000000 40480379900612463005652333302)
    (Row.mk 91669 122880 11461 15360 21161474447 5000000000 5060507248026221391556171128)
    (Row.mk 11461 15360 30569 40960 21161474447 5000000000 13495912012359706674713393939)
    (Row.mk 30569 40960 45863 61440 5293225141 1250000000 20245707029614441619013852953)
    (Row.mk 45863 61440 18349 24576 5293225141 1250000000 8099018410133486243866262779)
    (Row.mk 18349 24576 7647 10240 5293225141 1250000000 3374897500950260941888622372) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002.C02
end
