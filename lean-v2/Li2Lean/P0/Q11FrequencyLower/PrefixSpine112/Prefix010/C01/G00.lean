/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 8659 5120 41567 24576 60724287583 10000000000 12519574714480412450962920332)
    (Row.mk 41567 24576 103927 61440 60724287583 10000000000 31300725953541547868932683960)
    (Row.mk 103927 61440 69291 40960 60724287583 10000000000 20868343411151174919613135621)
    (Row.mk 69291 40960 51973 30720 30363792053 5000000000 15652152137878693567048169869)
    (Row.mk 51973 30720 207911 122880 30363792053 5000000000 62612186861268268887326118973)
    (Row.mk 207911 122880 6931 4096 30363792053 5000000000 2087192172090514430289384801) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix010.C01
end
