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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R003

open IK

private theorem root088_m3_q7F_vlo_066_cell000 :
    qlt (76651, 128000) (3, 5) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (76651, 128000) (3, 5)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (76651, 128000), (3, 5)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_066_cell000.1, root088_m3_q7F_vlo_066_cell000.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo09R003

end
