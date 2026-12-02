/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 5277 5120 126667 122880 26973957849 5000000000 47210749305992134843741244493)
    (Row.mk 126667 122880 63343 61440 26973957849 5000000000 23607191165897102419300480578)
    (Row.mk 63343 61440 8447 8192 26973957849 5000000000 3147867689214986050147118918)
    (Row.mk 8447 8192 31681 30720 53963139257 10000000000 11805412081322090907728902981)
    (Row.mk 31681 30720 126743 122880 53963139257 10000000000 47225281292989393121443532609)
    (Row.mk 126743 122880 21127 20480 53963139257 10000000000 7871485706888724578570411513) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C07
end
