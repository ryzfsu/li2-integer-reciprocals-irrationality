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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo08R000

open IK

private theorem root088_m3_q3F_vlo_056_cell000 :
    qlt (31397, 64000) (62943, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (31397, 64000) (62943, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell001 :
    qlt (62943, 128000) (15773, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (62943, 128000) (15773, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell002 :
    qlt (15773, 32000) (63241, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (15773, 32000) (63241, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell003 :
    qlt (63241, 128000) (6339, 12800) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (63241, 128000) (6339, 12800)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell004 :
    qlt (6339, 12800) (63539, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6339, 12800) (63539, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell005 :
    qlt (63539, 128000) (7961, 16000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (63539, 128000) (7961, 16000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell006 :
    qlt (7961, 16000) (63837, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7961, 16000) (63837, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell007 :
    qlt (63837, 128000) (31993, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (63837, 128000) (31993, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell008 :
    qlt (31993, 64000) (12827, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (31993, 64000) (12827, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_056_cell009 :
    qlt (12827, 25600) (16071, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (12827, 25600) (16071, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (31397, 64000), (62943, 128000), (15773, 32000), (63241, 128000),
  (6339, 12800), (63539, 128000), (7961, 16000), (63837, 128000),
  (31993, 64000), (12827, 25600), (16071, 32000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_056_cell000.1, root088_m3_q3F_vlo_056_cell000.2, root088_m3_q3F_vlo_056_cell001.1, root088_m3_q3F_vlo_056_cell001.2, root088_m3_q3F_vlo_056_cell002.1, root088_m3_q3F_vlo_056_cell002.2, root088_m3_q3F_vlo_056_cell003.1, root088_m3_q3F_vlo_056_cell003.2, root088_m3_q3F_vlo_056_cell004.1, root088_m3_q3F_vlo_056_cell004.2, root088_m3_q3F_vlo_056_cell005.1, root088_m3_q3F_vlo_056_cell005.2, root088_m3_q3F_vlo_056_cell006.1, root088_m3_q3F_vlo_056_cell006.2, root088_m3_q3F_vlo_056_cell007.1, root088_m3_q3F_vlo_056_cell007.2, root088_m3_q3F_vlo_056_cell008.1, root088_m3_q3F_vlo_056_cell008.2, root088_m3_q3F_vlo_056_cell009.1, root088_m3_q3F_vlo_056_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo08R000

end
