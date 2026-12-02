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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo05R002

open IK

private theorem root088_m3_q7F_vlo_037_cell000 :
    qlt (33441, 128000) (3359, 12800) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (33441, 128000) (3359, 12800)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell001 :
    qlt (3359, 12800) (33739, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (3359, 12800) (33739, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell002 :
    qlt (33739, 128000) (1059, 4000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (33739, 128000) (1059, 4000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell003 :
    qlt (1059, 4000) (34037, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (1059, 4000) (34037, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell004 :
    qlt (34037, 128000) (17093, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (34037, 128000) (17093, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell005 :
    qlt (17093, 64000) (6867, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (17093, 64000) (6867, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell006 :
    qlt (6867, 25600) (8621, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (6867, 25600) (8621, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell007 :
    qlt (8621, 32000) (34633, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (8621, 32000) (34633, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell008 :
    qlt (34633, 128000) (17391, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (34633, 128000) (17391, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_037_cell009 :
    qlt (17391, 64000) (34931, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (17391, 64000) (34931, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (33441, 128000), (3359, 12800), (33739, 128000), (1059, 4000),
  (34037, 128000), (17093, 64000), (6867, 25600), (8621, 32000),
  (34633, 128000), (17391, 64000), (34931, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_037_cell000.1, root088_m3_q7F_vlo_037_cell000.2, root088_m3_q7F_vlo_037_cell001.1, root088_m3_q7F_vlo_037_cell001.2, root088_m3_q7F_vlo_037_cell002.1, root088_m3_q7F_vlo_037_cell002.2, root088_m3_q7F_vlo_037_cell003.1, root088_m3_q7F_vlo_037_cell003.2, root088_m3_q7F_vlo_037_cell004.1, root088_m3_q7F_vlo_037_cell004.2, root088_m3_q7F_vlo_037_cell005.1, root088_m3_q7F_vlo_037_cell005.2, root088_m3_q7F_vlo_037_cell006.1, root088_m3_q7F_vlo_037_cell006.2, root088_m3_q7F_vlo_037_cell007.1, root088_m3_q7F_vlo_037_cell007.2, root088_m3_q7F_vlo_037_cell008.1, root088_m3_q7F_vlo_037_cell008.2, root088_m3_q7F_vlo_037_cell009.1, root088_m3_q7F_vlo_037_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo05R002

end
