/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 26257 20480 157561 122880 6035744603 1000000000 53095294857091801346068729747)
    (Row.mk 157561 122880 7879 6144 6035744603 1000000000 2654945071511936625948375832)
    (Row.mk 7879 6144 52533 40960 6035744603 1000000000 17700835996589055109015884888)
    (Row.mk 52533 40960 78809 61440 60365483747 10000000000 26553057267839937180915239496)
    (Row.mk 78809 61440 157637 122880 60365483747 10000000000 53109721067979633450702145968)
    (Row.mk 157637 122880 6569 5120 60365483747 10000000000 2213055316111217319049174077) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006C.C02
end
