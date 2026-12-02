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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi05R002

open IK

private theorem root088_m3_q7F_vhi_037_cell000 :
    qlt (569, 640) (1139, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (569, 640) (1139, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell001 :
    qlt (1139, 1280) (57, 64) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1139, 1280) (57, 64)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell002 :
    qlt (57, 64) (1141, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (57, 64) (1141, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell003 :
    qlt (1141, 1280) (571, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1141, 1280) (571, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell004 :
    qlt (571, 640) (1143, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (571, 640) (1143, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell005 :
    qlt (1143, 1280) (143, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1143, 1280) (143, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell006 :
    qlt (143, 160) (229, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (143, 160) (229, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell007 :
    qlt (229, 256) (573, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (229, 256) (573, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell008 :
    qlt (573, 640) (1147, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (573, 640) (1147, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_037_cell009 :
    qlt (1147, 1280) (287, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1147, 1280) (287, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (569, 640), (1139, 1280), (57, 64), (1141, 1280),
  (571, 640), (1143, 1280), (143, 160), (229, 256),
  (573, 640), (1147, 1280), (287, 320)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_037_cell000.1, root088_m3_q7F_vhi_037_cell000.2, root088_m3_q7F_vhi_037_cell001.1, root088_m3_q7F_vhi_037_cell001.2, root088_m3_q7F_vhi_037_cell002.1, root088_m3_q7F_vhi_037_cell002.2, root088_m3_q7F_vhi_037_cell003.1, root088_m3_q7F_vhi_037_cell003.2, root088_m3_q7F_vhi_037_cell004.1, root088_m3_q7F_vhi_037_cell004.2, root088_m3_q7F_vhi_037_cell005.1, root088_m3_q7F_vhi_037_cell005.2, root088_m3_q7F_vhi_037_cell006.1, root088_m3_q7F_vhi_037_cell006.2, root088_m3_q7F_vhi_037_cell007.1, root088_m3_q7F_vhi_037_cell007.2, root088_m3_q7F_vhi_037_cell008.1, root088_m3_q7F_vhi_037_cell008.2, root088_m3_q7F_vhi_037_cell009.1, root088_m3_q7F_vhi_037_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi05R002

end
