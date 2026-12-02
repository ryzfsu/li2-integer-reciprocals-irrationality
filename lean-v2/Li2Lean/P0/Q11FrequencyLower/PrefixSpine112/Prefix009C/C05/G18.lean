/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
open Li2Lean.P0.Q11Data.NatNu

theorem g18 : chainSix packedCoefficients
    (Row.mk 33781 20480 40541 24576 30232927643 5000000000 12326282872547506264196100125)
    (Row.mk 40541 24576 50681 30720 30232927643 5000000000 15408748748631803141800838171)
    (Row.mk 50681 30720 67581 40960 30232927643 5000000000 20546191872536396085685694943)
    (Row.mk 67581 40960 101381 61440 60468260151 10000000000 30821078115992487905220631371)
    (Row.mk 101381 61440 202781 122880 60468260151 10000000000 61645736837656092291016680180)
    (Row.mk 202781 122880 845 512 60468260151 10000000000 256872155977600226692962306) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix009C.C05
end
