/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 34237 20480 205441 122880 60593753809 10000000000 62146936419351297052975118310)
    (Row.mk 205441 122880 10273 6144 60593753809 10000000000 3107525790634145928608677602)
    (Row.mk 10273 6144 68493 40960 60593753809 10000000000 20718031732507241994397429771)
    (Row.mk 68493 40960 102749 61440 7574584047 1250000000 31078837286934593238269976775)
    (Row.mk 102749 61440 205517 122880 7574584047 1250000000 62161253941726766901309245802)
    (Row.mk 205517 122880 2141 1280 7574584047 1250000000 647550346886415976721637914) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009D.C03
end
