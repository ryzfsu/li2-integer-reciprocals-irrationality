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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi04R003

open IK

private theorem root088_m3_q5F_vhi_031_cell000 :
    qlt (539, 640) (1079, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (539, 640) (1079, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell001 :
    qlt (1079, 1280) (27, 32) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1079, 1280) (27, 32)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell002 :
    qlt (27, 32) (1081, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (27, 32) (1081, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell003 :
    qlt (1081, 1280) (541, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1081, 1280) (541, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell004 :
    qlt (541, 640) (1083, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (541, 640) (1083, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell005 :
    qlt (1083, 1280) (271, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1083, 1280) (271, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell006 :
    qlt (271, 320) (217, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (271, 320) (217, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell007 :
    qlt (217, 256) (543, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (217, 256) (543, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell008 :
    qlt (543, 640) (1087, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (543, 640) (1087, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_031_cell009 :
    qlt (1087, 1280) (17, 20) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1087, 1280) (17, 20)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (539, 640), (1079, 1280), (27, 32), (1081, 1280),
  (541, 640), (1083, 1280), (271, 320), (217, 256),
  (543, 640), (1087, 1280), (17, 20)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_031_cell000.1, root088_m3_q5F_vhi_031_cell000.2, root088_m3_q5F_vhi_031_cell001.1, root088_m3_q5F_vhi_031_cell001.2, root088_m3_q5F_vhi_031_cell002.1, root088_m3_q5F_vhi_031_cell002.2, root088_m3_q5F_vhi_031_cell003.1, root088_m3_q5F_vhi_031_cell003.2, root088_m3_q5F_vhi_031_cell004.1, root088_m3_q5F_vhi_031_cell004.2, root088_m3_q5F_vhi_031_cell005.1, root088_m3_q5F_vhi_031_cell005.2, root088_m3_q5F_vhi_031_cell006.1, root088_m3_q5F_vhi_031_cell006.2, root088_m3_q5F_vhi_031_cell007.1, root088_m3_q5F_vhi_031_cell007.2, root088_m3_q5F_vhi_031_cell008.1, root088_m3_q5F_vhi_031_cell008.2, root088_m3_q5F_vhi_031_cell009.1, root088_m3_q5F_vhi_031_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi04R003

end
