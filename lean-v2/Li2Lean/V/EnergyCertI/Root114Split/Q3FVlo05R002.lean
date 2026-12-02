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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo05R002

open IK

private theorem root088_m3_q3F_vlo_037_cell000 :
    qlt (8621, 32000) (34633, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8621, 32000) (34633, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell001 :
    qlt (34633, 128000) (17391, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (34633, 128000) (17391, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell002 :
    qlt (17391, 64000) (34931, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (17391, 64000) (34931, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell003 :
    qlt (34931, 128000) (877, 3200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (34931, 128000) (877, 3200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell004 :
    qlt (877, 3200) (35229, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (877, 3200) (35229, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell005 :
    qlt (35229, 128000) (17689, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (35229, 128000) (17689, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell006 :
    qlt (17689, 64000) (35527, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (17689, 64000) (35527, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell007 :
    qlt (35527, 128000) (8919, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (35527, 128000) (8919, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell008 :
    qlt (8919, 32000) (1433, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8919, 32000) (1433, 5120)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_037_cell009 :
    qlt (1433, 5120) (17987, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1433, 5120) (17987, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (8621, 32000), (34633, 128000), (17391, 64000), (34931, 128000),
  (877, 3200), (35229, 128000), (17689, 64000), (35527, 128000),
  (8919, 32000), (1433, 5120), (17987, 64000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_037_cell000.1, root088_m3_q3F_vlo_037_cell000.2, root088_m3_q3F_vlo_037_cell001.1, root088_m3_q3F_vlo_037_cell001.2, root088_m3_q3F_vlo_037_cell002.1, root088_m3_q3F_vlo_037_cell002.2, root088_m3_q3F_vlo_037_cell003.1, root088_m3_q3F_vlo_037_cell003.2, root088_m3_q3F_vlo_037_cell004.1, root088_m3_q3F_vlo_037_cell004.2, root088_m3_q3F_vlo_037_cell005.1, root088_m3_q3F_vlo_037_cell005.2, root088_m3_q3F_vlo_037_cell006.1, root088_m3_q3F_vlo_037_cell006.2, root088_m3_q3F_vlo_037_cell007.1, root088_m3_q3F_vlo_037_cell007.2, root088_m3_q3F_vlo_037_cell008.1, root088_m3_q3F_vlo_037_cell008.2, root088_m3_q3F_vlo_037_cell009.1, root088_m3_q3F_vlo_037_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo05R002

end
