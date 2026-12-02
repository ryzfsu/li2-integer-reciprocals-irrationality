/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 16197 10240 194383 122880 60275001103 10000000000 60062238505969124591534040741)
    (Row.mk 194383 122880 97201 61440 60275001103 10000000000 30032911551406425964384331189)
    (Row.mk 97201 61440 64807 40960 60275001103 10000000000 20023135896749481481654545760)
    (Row.mk 64807 40960 4861 3072 1883591253 312500000 1501824806706939657634046779)
    (Row.mk 4861 3072 194459 122880 1883591253 312500000 60076576836901961268832208263)
    (Row.mk 194459 122880 32413 20480 1883591253 312500000 10013360232687208781332215820) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009.C03
end
