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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi03R002

open IK

private theorem root088_m3_q3F_vhi_023_cell000 :
    qlt (499, 640) (999, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (499, 640) (999, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell001 :
    qlt (999, 1280) (25, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (999, 1280) (25, 32)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell002 :
    qlt (25, 32) (1001, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (25, 32) (1001, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell003 :
    qlt (1001, 1280) (501, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1001, 1280) (501, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell004 :
    qlt (501, 640) (1003, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (501, 640) (1003, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell005 :
    qlt (1003, 1280) (251, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1003, 1280) (251, 320)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell006 :
    qlt (251, 320) (201, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (251, 320) (201, 256)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell007 :
    qlt (201, 256) (503, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (201, 256) (503, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell008 :
    qlt (503, 640) (1007, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (503, 640) (1007, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_023_cell009 :
    qlt (1007, 1280) (63, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1007, 1280) (63, 80)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (499, 640), (999, 1280), (25, 32), (1001, 1280),
  (501, 640), (1003, 1280), (251, 320), (201, 256),
  (503, 640), (1007, 1280), (63, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_023_cell000.1, root088_m3_q3F_vhi_023_cell000.2, root088_m3_q3F_vhi_023_cell001.1, root088_m3_q3F_vhi_023_cell001.2, root088_m3_q3F_vhi_023_cell002.1, root088_m3_q3F_vhi_023_cell002.2, root088_m3_q3F_vhi_023_cell003.1, root088_m3_q3F_vhi_023_cell003.2, root088_m3_q3F_vhi_023_cell004.1, root088_m3_q3F_vhi_023_cell004.2, root088_m3_q3F_vhi_023_cell005.1, root088_m3_q3F_vhi_023_cell005.2, root088_m3_q3F_vhi_023_cell006.1, root088_m3_q3F_vhi_023_cell006.2, root088_m3_q3F_vhi_023_cell007.1, root088_m3_q3F_vhi_023_cell007.2, root088_m3_q3F_vhi_023_cell008.1, root088_m3_q3F_vhi_023_cell008.2, root088_m3_q3F_vhi_023_cell009.1, root088_m3_q3F_vhi_023_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi03R002

end
