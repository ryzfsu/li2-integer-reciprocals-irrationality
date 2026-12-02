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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo07R001

open IK

private theorem root088_m3_q6F_vlo_050_cell000 :
    qlt (51917, 128000) (26033, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (51917, 128000) (26033, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell001 :
    qlt (26033, 64000) (10443, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (26033, 64000) (10443, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell002 :
    qlt (10443, 25600) (13091, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10443, 25600) (13091, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell003 :
    qlt (13091, 32000) (52513, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13091, 32000) (52513, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell004 :
    qlt (52513, 128000) (26331, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (52513, 128000) (26331, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell005 :
    qlt (26331, 64000) (52811, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (26331, 64000) (52811, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell006 :
    qlt (52811, 128000) (331, 800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (52811, 128000) (331, 800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell007 :
    qlt (331, 800) (53109, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (331, 800) (53109, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell008 :
    qlt (53109, 128000) (26629, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (53109, 128000) (26629, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_050_cell009 :
    qlt (26629, 64000) (53407, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (26629, 64000) (53407, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (51917, 128000), (26033, 64000), (10443, 25600), (13091, 32000),
  (52513, 128000), (26331, 64000), (52811, 128000), (331, 800),
  (53109, 128000), (26629, 64000), (53407, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_050_cell000.1, root088_m3_q6F_vlo_050_cell000.2, root088_m3_q6F_vlo_050_cell001.1, root088_m3_q6F_vlo_050_cell001.2, root088_m3_q6F_vlo_050_cell002.1, root088_m3_q6F_vlo_050_cell002.2, root088_m3_q6F_vlo_050_cell003.1, root088_m3_q6F_vlo_050_cell003.2, root088_m3_q6F_vlo_050_cell004.1, root088_m3_q6F_vlo_050_cell004.2, root088_m3_q6F_vlo_050_cell005.1, root088_m3_q6F_vlo_050_cell005.2, root088_m3_q6F_vlo_050_cell006.1, root088_m3_q6F_vlo_050_cell006.2, root088_m3_q6F_vlo_050_cell007.1, root088_m3_q6F_vlo_050_cell007.2, root088_m3_q6F_vlo_050_cell008.1, root088_m3_q6F_vlo_050_cell008.2, root088_m3_q6F_vlo_050_cell009.1, root088_m3_q6F_vlo_050_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo07R001

end
