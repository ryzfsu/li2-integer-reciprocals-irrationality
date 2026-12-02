/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 12349 20480 74113 122880 4316634191 1250000000 37067490175068419966798798009)
    (Row.mk 74113 122880 18533 30720 4316634191 1250000000 9267800172709053390598852373)
    (Row.mk 18533 30720 24717 40960 4316634191 1250000000 12358303722194706171102905922)
    (Row.mk 24717 40960 7417 12288 8640290187 2500000000 3707862160232414924886481220)
    (Row.mk 7417 12288 74189 122880 8640290187 2500000000 37082331998068315260245024594)
    (Row.mk 74189 122880 773 1280 8640290187 2500000000 386312941185714803157143312) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000D.C03
end
