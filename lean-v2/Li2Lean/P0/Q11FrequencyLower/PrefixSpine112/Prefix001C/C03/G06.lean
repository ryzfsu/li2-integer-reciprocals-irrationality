/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
open Li2Lean.P0.Q11Data.NatNu

theorem g06 : chainSix packedCoefficients
    (Row.mk 2827 4096 84829 122880 9868575451 2500000000 39154205152656772653592688186)
    (Row.mk 84829 122880 5303 7680 9868575451 2500000000 2447368429245739888797837123)
    (Row.mk 5303 7680 28289 40960 9868575451 2500000000 13053861516416673425776261717)
    (Row.mk 28289 40960 42443 61440 19749473019 5000000000 19582637098310457925680313973)
    (Row.mk 42443 61440 16981 24576 19749473019 5000000000 7833792762010823653312871474)
    (Row.mk 16981 24576 7077 10240 19749473019 5000000000 3264387782463268095341397099) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine112.Prefix001C.C03
end
