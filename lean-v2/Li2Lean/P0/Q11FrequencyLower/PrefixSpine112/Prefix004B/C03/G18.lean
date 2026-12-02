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

theorem g18 : chainSix packedCoefficients
    (Row.mk 20861 20480 25037 24576 53547950047 10000000000 9385462648040624589785480231)
    (Row.mk 25037 24576 31301 30720 53547950047 10000000000 11732736947718043283436634396)
    (Row.mk 31301 30720 41741 40960 53547950047 10000000000 15644860773938879713615674560)
    (Row.mk 41741 40960 62621 61440 428507849 80000000 23469108416520551463012534990)
    (Row.mk 62621 61440 125261 122880 428507849 80000000 46941851324550145001173560475)
    (Row.mk 125261 122880 261 256 428507849 80000000 97803095409059050905958802) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix004B.C03
end
