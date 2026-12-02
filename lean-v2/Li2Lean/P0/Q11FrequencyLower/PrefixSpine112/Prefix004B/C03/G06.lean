/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 20823 20480 124957 122880 1337142691 250000000 46883697091987149502227845456)
    (Row.mk 124957 122880 7811 7680 1337142691 250000000 2930458242481820546439108304)
    (Row.mk 7811 7680 8333 8192 1337142691 250000000 3126064443176761833416694012)
    (Row.mk 8333 8192 62507 61440 53501285949 10000000000 23447300697909322552369184006)
    (Row.mk 62507 61440 125033 122880 53501285949 10000000000 46898236124215379430462637031)
    (Row.mk 125033 122880 10421 10240 53501285949 10000000000 3908489236070518908759529880) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
end
