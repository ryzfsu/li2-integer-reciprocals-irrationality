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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi04R002

open IK

private theorem root088_m3_q5F_vhi_030_cell000 :
    qlt (267, 320) (1069, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (267, 320) (1069, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell001 :
    qlt (1069, 1280) (107, 128) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1069, 1280) (107, 128)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell002 :
    qlt (107, 128) (1071, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (107, 128) (1071, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell003 :
    qlt (1071, 1280) (67, 80) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1071, 1280) (67, 80)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell004 :
    qlt (67, 80) (1073, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (67, 80) (1073, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell005 :
    qlt (1073, 1280) (537, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1073, 1280) (537, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell006 :
    qlt (537, 640) (215, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (537, 640) (215, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell007 :
    qlt (215, 256) (269, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (215, 256) (269, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell008 :
    qlt (269, 320) (1077, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (269, 320) (1077, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_030_cell009 :
    qlt (1077, 1280) (539, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1077, 1280) (539, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (267, 320), (1069, 1280), (107, 128), (1071, 1280),
  (67, 80), (1073, 1280), (537, 640), (215, 256),
  (269, 320), (1077, 1280), (539, 640)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_030_cell000.1, root088_m3_q5F_vhi_030_cell000.2, root088_m3_q5F_vhi_030_cell001.1, root088_m3_q5F_vhi_030_cell001.2, root088_m3_q5F_vhi_030_cell002.1, root088_m3_q5F_vhi_030_cell002.2, root088_m3_q5F_vhi_030_cell003.1, root088_m3_q5F_vhi_030_cell003.2, root088_m3_q5F_vhi_030_cell004.1, root088_m3_q5F_vhi_030_cell004.2, root088_m3_q5F_vhi_030_cell005.1, root088_m3_q5F_vhi_030_cell005.2, root088_m3_q5F_vhi_030_cell006.1, root088_m3_q5F_vhi_030_cell006.2, root088_m3_q5F_vhi_030_cell007.1, root088_m3_q5F_vhi_030_cell007.2, root088_m3_q5F_vhi_030_cell008.1, root088_m3_q5F_vhi_030_cell008.2, root088_m3_q5F_vhi_030_cell009.1, root088_m3_q5F_vhi_030_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi04R002

end
