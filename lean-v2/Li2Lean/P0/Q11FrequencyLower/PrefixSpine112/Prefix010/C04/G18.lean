/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34921 20480 41909 24576 15206670039 2500000000 12583978115258156179980174084)
    (Row.mk 41909 24576 52391 30720 15206670039 2500000000 15730867042171481396130746286)
    (Row.mk 52391 30720 69861 40960 15206670039 2500000000 20975681917632468221564617117)
    (Row.mk 69861 40960 104801 61440 60830213513 10000000000 31465311664463306928053433736)
    (Row.mk 104801 61440 209621 122880 60830213513 10000000000 62934200896774948553898608954)
    (Row.mk 209621 122880 1747 1024 60830213513 10000000000 524481487137031698606181244) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C04
end
