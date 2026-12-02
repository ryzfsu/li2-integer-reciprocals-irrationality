/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 25801 20480 30965 24576 14988203059 2500000000 10515160944535910703734933789)
    (Row.mk 30965 24576 38711 30720 14988203059 2500000000 13144853321562566660560805320)
    (Row.mk 38711 30720 51621 40960 14988203059 2500000000 17527673945264941694491331150)
    (Row.mk 51621 40960 77441 61440 59961610893 10000000000 26293315185658058155277124604)
    (Row.mk 77441 61440 154901 122880 59961610893 10000000000 52590238892817026987944856811)
    (Row.mk 154901 122880 1291 1024 59961610893 10000000000 438282061669170358138864240) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C04
end
