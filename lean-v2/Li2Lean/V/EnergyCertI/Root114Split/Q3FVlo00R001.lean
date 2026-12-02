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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R001

open IK

private theorem root088_m3_q3F_vlo_001_cell000 :
    qlt (3259, 256000) (213, 16000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (3259, 256000) (213, 16000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell001 :
    qlt (213, 16000) (3557, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (213, 16000) (3557, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell002 :
    qlt (3557, 256000) (7263, 512000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (3557, 256000) (7263, 512000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell003 :
    qlt (7263, 512000) (1853, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7263, 512000) (1853, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell004 :
    qlt (1853, 128000) (7561, 512000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1853, 128000) (7561, 512000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell005 :
    qlt (7561, 512000) (771, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7561, 512000) (771, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell006 :
    qlt (771, 51200) (7859, 512000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (771, 51200) (7859, 512000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell007 :
    qlt (7859, 512000) (1001, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7859, 512000) (1001, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell008 :
    qlt (1001, 64000) (8157, 512000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1001, 64000) (8157, 512000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_001_cell009 :
    qlt (8157, 512000) (4153, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8157, 512000) (4153, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (3259, 256000), (213, 16000), (3557, 256000), (7263, 512000),
  (1853, 128000), (7561, 512000), (771, 51200), (7859, 512000),
  (1001, 64000), (8157, 512000), (4153, 256000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_001_cell000.1, root088_m3_q3F_vlo_001_cell000.2, root088_m3_q3F_vlo_001_cell001.1, root088_m3_q3F_vlo_001_cell001.2, root088_m3_q3F_vlo_001_cell002.1, root088_m3_q3F_vlo_001_cell002.2, root088_m3_q3F_vlo_001_cell003.1, root088_m3_q3F_vlo_001_cell003.2, root088_m3_q3F_vlo_001_cell004.1, root088_m3_q3F_vlo_001_cell004.2, root088_m3_q3F_vlo_001_cell005.1, root088_m3_q3F_vlo_001_cell005.2, root088_m3_q3F_vlo_001_cell006.1, root088_m3_q3F_vlo_001_cell006.2, root088_m3_q3F_vlo_001_cell007.1, root088_m3_q3F_vlo_001_cell007.2, root088_m3_q3F_vlo_001_cell008.1, root088_m3_q3F_vlo_001_cell008.2, root088_m3_q3F_vlo_001_cell009.1, root088_m3_q3F_vlo_001_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R001

end
