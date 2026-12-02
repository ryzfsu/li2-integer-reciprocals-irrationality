/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 12777 10240 153343 122880 29859347191 5000000000 52294293311001996247571004391)
    (Row.mk 153343 122880 76681 61440 29859347191 5000000000 26148951488787786556762758531)
    (Row.mk 76681 61440 51127 40960 29859347191 5000000000 17433837543298424335988205307)
    (Row.mk 51127 40960 3835 3072 7465985969 1250000000 1307628056699101174325838597)
    (Row.mk 3835 3072 153419 122880 7465985969 1250000000 52308731891784845224665064597)
    (Row.mk 153419 122880 25573 20480 7465985969 1250000000 8718723583560102858812091416) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix006B.C01
end
