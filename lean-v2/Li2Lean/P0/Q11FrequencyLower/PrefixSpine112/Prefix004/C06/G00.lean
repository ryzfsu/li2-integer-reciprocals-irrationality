/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 2553 2560 122563 122880 52820739243 10000000000 46425553995552717367190168966)
    (Row.mk 122563 122880 61291 61440 52820739243 10000000000 23214595656407717239060221328)
    (Row.mk 61291 61440 40867 40960 52820739243 10000000000 15477609536569048577055133839)
    (Row.mk 40867 40960 6131 6144 52836817329 10000000000 2321823294311631900745917055)
    (Row.mk 6131 6144 122639 122880 52836817329 10000000000 46440103142396696691501061976)
    (Row.mk 122639 122880 20443 20480 52836817329 10000000000 7740623396367350932863764251) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004.C06
end
