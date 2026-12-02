/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34997 20480 210001 122880 15213788701 2500000000 63005750537904072774056217148)
    (Row.mk 210001 122880 10501 6144 15213788701 2500000000 3150466396713790633110566458)
    (Row.mk 10501 6144 70013 40960 15213788701 2500000000 21004301774165765278866605992)
    (Row.mk 70013 40960 105029 61440 12171749443 2000000000 31508241351284955172565832483)
    (Row.mk 105029 61440 210077 122880 12171749443 2000000000 63020060074495043917381157859)
    (Row.mk 210077 122880 4377 2560 12171749443 2000000000 1312992446630710082597479845) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C05
end
