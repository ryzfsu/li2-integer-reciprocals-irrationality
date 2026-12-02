/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 17137 20480 102841 122880 46542762493 10000000000 42638057822667920162525961782)
    (Row.mk 102841 122880 5143 6144 46542762493 10000000000 2132085959261266963989689874)
    (Row.mk 5143 6144 34293 40960 46542762493 10000000000 14215126840495747115120150763)
    (Row.mk 34293 40960 51449 61440 4656300803 1000000000 21324520915730199307154374106)
    (Row.mk 51449 61440 102917 122880 4656300803 1000000000 42652703115151580967781678586)
    (Row.mk 102917 122880 4289 5120 4656300803 1000000000 1777348515523648163085122207) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix002D.C02
end
