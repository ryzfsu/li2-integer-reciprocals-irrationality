/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2067 4096 62029 122880 27861369427 10000000000 34698941464090417806584237124)
    (Row.mk 62029 122880 1939 3840 27861369427 10000000000 1084458753076748888776798616)
    (Row.mk 1939 3840 20689 40960 27861369427 10000000000 11568806228011778147452243946)
    (Row.mk 20689 40960 31043 61440 6975007117 2500000000 17355078610422145948336229030)
    (Row.mk 31043 61440 12421 24576 6975007117 2500000000 6942779141779718778579759795)
    (Row.mk 12421 24576 5177 10240 6975007117 2500000000 2893136179017832543968463639) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C01
end
