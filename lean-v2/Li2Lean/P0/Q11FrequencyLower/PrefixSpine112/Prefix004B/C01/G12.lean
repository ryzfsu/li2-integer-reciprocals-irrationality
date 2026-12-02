/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 2069 2048 124159 122880 53266371511 10000000000 46731018085482076104933757368)
    (Row.mk 124159 122880 62089 61440 53266371511 10000000000 23367326854061565464041291786)
    (Row.mk 62089 61440 41399 40960 53266371511 10000000000 15579429770263338541649960739)
    (Row.mk 41399 40960 15527 15360 10656423017 2000000000 5842740611685923873572812413)
    (Row.mk 15527 15360 24847 24576 10656423017 2000000000 9349112091243983267295830210)
    (Row.mk 24847 24576 20709 20480 10656423017 2000000000 7791532666498708251864012532) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C01
end
