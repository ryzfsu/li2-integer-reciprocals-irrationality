/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33097 20480 198601 122880 60327173403 10000000000 60857791204533830116717445944)
    (Row.mk 198601 122880 9931 6144 60327173403 10000000000 3043068687668342416533299414)
    (Row.mk 9931 6144 66213 40960 60327173403 10000000000 20288318764385288681945574382)
    (Row.mk 66213 40960 99329 61440 30164290193 5000000000 30434269411951240085265314355)
    (Row.mk 99329 61440 198677 122880 30164290193 5000000000 60872121345608287233084655154)
    (Row.mk 198677 122880 8279 5120 30164290193 5000000000 2536487660761453474249412505) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009B.C04
end
