/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyLower.NatNu.Endpoints

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
open Li2Lean.P0.Q11Data.NatNu

theorem g12 : chainSix packedCoefficients
    (Row.mk 9623 10240 23099 24576 25367806339 5000000000 9014203199020112173420754164)
    (Row.mk 23099 24576 57757 61440 25367806339 5000000000 22537330618102946819401012701)
    (Row.mk 57757 61440 38511 40960 25367806339 5000000000 15026102151682661290072096694)
    (Row.mk 38511 40960 3611 3840 50753155573 10000000000 1408810989113507250595658169)
    (Row.mk 3611 3840 115571 122880 50753155573 10000000000 45085596825964036763560250500)
    (Row.mk 115571 122880 3853 4096 50753155573 10000000000 1502974732601626500106437856) = true := by
  apply Endpoints.six_sound
  decide +kernel

end Li2Lean.P0.Q11Data.PrefixSpine093.Prefix003C.C06
end
