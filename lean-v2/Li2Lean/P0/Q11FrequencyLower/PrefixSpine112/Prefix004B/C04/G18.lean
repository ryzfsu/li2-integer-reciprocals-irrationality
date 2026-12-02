/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 20937 20480 125641 122880 26835933887 5000000000 47014537021533654485748657850)
    (Row.mk 125641 122880 6283 6144 26835933887 5000000000 2350908555003719393821645098)
    (Row.mk 6283 6144 41893 40960 26835933887 5000000000 15673935053000035559473223136)
    (Row.mk 41893 40960 62849 61440 53687304313 10000000000 23512719599157679176415832845)
    (Row.mk 62849 61440 125717 122880 53687304313 10000000000 47029073218024688930686874848)
    (Row.mk 125717 122880 5239 5120 53687304313 10000000000 1959696134088860125561250248) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C04
end
