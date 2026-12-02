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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi01R003

open IK

private theorem root088_m3_q7F_vhi_010_cell000 :
    qlt (217, 320) (869, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (217, 320) (869, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell001 :
    qlt (869, 1280) (87, 128) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (869, 1280) (87, 128)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell002 :
    qlt (87, 128) (871, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (87, 128) (871, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell003 :
    qlt (871, 1280) (109, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (871, 1280) (109, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell004 :
    qlt (109, 160) (873, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (109, 160) (873, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell005 :
    qlt (873, 1280) (437, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (873, 1280) (437, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell006 :
    qlt (437, 640) (175, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (437, 640) (175, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell007 :
    qlt (175, 256) (219, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (175, 256) (219, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell008 :
    qlt (219, 320) (877, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (219, 320) (877, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_010_cell009 :
    qlt (877, 1280) (439, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (877, 1280) (439, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (217, 320), (869, 1280), (87, 128), (871, 1280),
  (109, 160), (873, 1280), (437, 640), (175, 256),
  (219, 320), (877, 1280), (439, 640)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_010_cell000.1, root088_m3_q7F_vhi_010_cell000.2, root088_m3_q7F_vhi_010_cell001.1, root088_m3_q7F_vhi_010_cell001.2, root088_m3_q7F_vhi_010_cell002.1, root088_m3_q7F_vhi_010_cell002.2, root088_m3_q7F_vhi_010_cell003.1, root088_m3_q7F_vhi_010_cell003.2, root088_m3_q7F_vhi_010_cell004.1, root088_m3_q7F_vhi_010_cell004.2, root088_m3_q7F_vhi_010_cell005.1, root088_m3_q7F_vhi_010_cell005.2, root088_m3_q7F_vhi_010_cell006.1, root088_m3_q7F_vhi_010_cell006.2, root088_m3_q7F_vhi_010_cell007.1, root088_m3_q7F_vhi_010_cell007.2, root088_m3_q7F_vhi_010_cell008.1, root088_m3_q7F_vhi_010_cell008.2, root088_m3_q7F_vhi_010_cell009.1, root088_m3_q7F_vhi_010_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi01R003

end
