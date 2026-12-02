/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 10791 20480 12953 24576 29558642929 10000000000 7047362014896579634131691532)
    (Row.mk 12953 24576 4049 7680 29558642929 10000000000 2202533865162720685428249597)
    (Row.mk 4049 7680 21601 40960 29558642929 10000000000 11748091188045958770874737728)
    (Row.mk 21601 40960 32411 61440 369899777 125000000 17624002619550365269539255660)
    (Row.mk 32411 61440 64841 122880 369899777 125000000 35251736867506883527466353863)
    (Row.mk 64841 122880 1081 2048 369899777 125000000 587591140822851978546601578) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix000.C07
end
