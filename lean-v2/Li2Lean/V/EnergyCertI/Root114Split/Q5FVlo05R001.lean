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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo05R001

open IK

private theorem root088_m3_q5F_vlo_036_cell000 :
    qlt (321, 1280) (32249, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (321, 1280) (32249, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell001 :
    qlt (32249, 128000) (16199, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (32249, 128000) (16199, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell002 :
    qlt (16199, 64000) (32547, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (16199, 64000) (32547, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell003 :
    qlt (32547, 128000) (4087, 16000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (32547, 128000) (4087, 16000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell004 :
    qlt (4087, 16000) (6569, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (4087, 16000) (6569, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell005 :
    qlt (6569, 25600) (16497, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (6569, 25600) (16497, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell006 :
    qlt (16497, 64000) (33143, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (16497, 64000) (33143, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell007 :
    qlt (33143, 128000) (8323, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (33143, 128000) (8323, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell008 :
    qlt (8323, 32000) (33441, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (8323, 32000) (33441, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_036_cell009 :
    qlt (33441, 128000) (3359, 12800) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (33441, 128000) (3359, 12800)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (321, 1280), (32249, 128000), (16199, 64000), (32547, 128000),
  (4087, 16000), (6569, 25600), (16497, 64000), (33143, 128000),
  (8323, 32000), (33441, 128000), (3359, 12800)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_036_cell000.1, root088_m3_q5F_vlo_036_cell000.2, root088_m3_q5F_vlo_036_cell001.1, root088_m3_q5F_vlo_036_cell001.2, root088_m3_q5F_vlo_036_cell002.1, root088_m3_q5F_vlo_036_cell002.2, root088_m3_q5F_vlo_036_cell003.1, root088_m3_q5F_vlo_036_cell003.2, root088_m3_q5F_vlo_036_cell004.1, root088_m3_q5F_vlo_036_cell004.2, root088_m3_q5F_vlo_036_cell005.1, root088_m3_q5F_vlo_036_cell005.2, root088_m3_q5F_vlo_036_cell006.1, root088_m3_q5F_vlo_036_cell006.2, root088_m3_q5F_vlo_036_cell007.1, root088_m3_q5F_vlo_036_cell007.2, root088_m3_q5F_vlo_036_cell008.1, root088_m3_q5F_vlo_036_cell008.2, root088_m3_q5F_vlo_036_cell009.1, root088_m3_q5F_vlo_036_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo05R001

end
