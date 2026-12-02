/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 25307 20480 151861 122880 59474459561 10000000000 52012695158227781111933309704)
    (Row.mk 151861 122880 3797 3072 59474459561 10000000000 1300407648644107382868544945)
    (Row.mk 3797 3072 50633 40960 59474459561 10000000000 17339972239604727135357570725)
    (Row.mk 50633 40960 75959 61440 29742018531 5000000000 26011763738690227893067048243)
    (Row.mk 75959 61440 151937 122880 29742018531 5000000000 52027138221466134005666092141)
    (Row.mk 151937 122880 12663 10240 29742018531 5000000000 4335895745922852563853673547) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006.C06
end
