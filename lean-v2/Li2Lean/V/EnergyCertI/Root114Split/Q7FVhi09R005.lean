/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
/-
Generated certificate data
from v13 `v-reference-data.tex` (sha256 e3983e04...cd9b).  elaborated.
-/

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R005

open IK

private theorem root088_m3_q7F_vhi_068_cell000 :
    qlt (10239, 10240) (20479, 20480) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (10239, 10240) (20479, 20480)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_068_cell001 :
    qlt (20479, 20480) (40959, 40960) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (20479, 20480) (40959, 40960)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_068_cell002 :
    qlt (40959, 40960) (1, 1) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (40959, 40960) (1, 1)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (10239, 10240), (20479, 20480), (40959, 40960), (1, 1)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_068_cell000.1, root088_m3_q7F_vhi_068_cell000.2, root088_m3_q7F_vhi_068_cell001.1, root088_m3_q7F_vhi_068_cell001.2, root088_m3_q7F_vhi_068_cell002.1, root088_m3_q7F_vhi_068_cell002.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R005

end
