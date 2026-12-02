/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
open Li2Lean.P0.Q11Data.NatNu

theorem g00 : chainSix packedCoefficients
    (Row.mk 6037 5120 144907 122880 291001783 50000000 50690148469964029223674544007)
    (Row.mk 144907 122880 72463 61440 291001783 50000000 25346882384713591096469118564)
    (Row.mk 72463 61440 9663 8192 291001783 50000000 3379825403549336810300530053)
    (Row.mk 9663 8192 36241 30720 14552906277 2500000000 12675249330351496977566783561)
    (Row.mk 36241 30720 144983 122880 14552906277 2500000000 50704613573928337292261512400)
    (Row.mk 144983 122880 24167 20480 14552906277 2500000000 8451371635135074527175872680) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix005C.C07
end
