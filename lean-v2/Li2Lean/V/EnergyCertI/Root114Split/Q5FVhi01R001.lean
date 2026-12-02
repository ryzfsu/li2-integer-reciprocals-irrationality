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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi01R001

open IK

private theorem root088_m3_q5F_vhi_008_cell000 :
    qlt (53, 80) (849, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (53, 80) (849, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell001 :
    qlt (849, 1280) (85, 128) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (849, 1280) (85, 128)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell002 :
    qlt (85, 128) (851, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (85, 128) (851, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell003 :
    qlt (851, 1280) (213, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (851, 1280) (213, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell004 :
    qlt (213, 320) (853, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (213, 320) (853, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell005 :
    qlt (853, 1280) (427, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (853, 1280) (427, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell006 :
    qlt (427, 640) (171, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (427, 640) (171, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell007 :
    qlt (171, 256) (107, 160) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (171, 256) (107, 160)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell008 :
    qlt (107, 160) (857, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (107, 160) (857, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_008_cell009 :
    qlt (857, 1280) (429, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (857, 1280) (429, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (53, 80), (849, 1280), (85, 128), (851, 1280),
  (213, 320), (853, 1280), (427, 640), (171, 256),
  (107, 160), (857, 1280), (429, 640)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_008_cell000.1, root088_m3_q5F_vhi_008_cell000.2, root088_m3_q5F_vhi_008_cell001.1, root088_m3_q5F_vhi_008_cell001.2, root088_m3_q5F_vhi_008_cell002.1, root088_m3_q5F_vhi_008_cell002.2, root088_m3_q5F_vhi_008_cell003.1, root088_m3_q5F_vhi_008_cell003.2, root088_m3_q5F_vhi_008_cell004.1, root088_m3_q5F_vhi_008_cell004.2, root088_m3_q5F_vhi_008_cell005.1, root088_m3_q5F_vhi_008_cell005.2, root088_m3_q5F_vhi_008_cell006.1, root088_m3_q5F_vhi_008_cell006.2, root088_m3_q5F_vhi_008_cell007.1, root088_m3_q5F_vhi_008_cell007.2, root088_m3_q5F_vhi_008_cell008.1, root088_m3_q5F_vhi_008_cell008.2, root088_m3_q5F_vhi_008_cell009.1, root088_m3_q5F_vhi_008_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi01R001

end
