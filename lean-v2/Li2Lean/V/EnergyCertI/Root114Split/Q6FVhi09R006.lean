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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi09R006

open IK

private theorem root088_m3_q6F_vhi_069_cell000 :
    qlt (40959, 40960) (1, 1) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (40959, 40960) (1, 1)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (40959, 40960), (1, 1)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_069_cell000.1, root088_m3_q6F_vhi_069_cell000.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi09R006

end
