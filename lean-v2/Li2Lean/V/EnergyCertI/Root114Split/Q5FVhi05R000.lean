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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R000

open IK

private theorem root088_m3_q5F_vhi_035_cell000 :
    qlt (559, 640) (1119, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (559, 640) (1119, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell001 :
    qlt (1119, 1280) (7, 8) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1119, 1280) (7, 8)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell002 :
    qlt (7, 8) (1121, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (7, 8) (1121, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell003 :
    qlt (1121, 1280) (561, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1121, 1280) (561, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell004 :
    qlt (561, 640) (1123, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (561, 640) (1123, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell005 :
    qlt (1123, 1280) (281, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1123, 1280) (281, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell006 :
    qlt (281, 320) (225, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (281, 320) (225, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell007 :
    qlt (225, 256) (563, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (225, 256) (563, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell008 :
    qlt (563, 640) (1127, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (563, 640) (1127, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_035_cell009 :
    qlt (1127, 1280) (141, 160) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1127, 1280) (141, 160)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (559, 640), (1119, 1280), (7, 8), (1121, 1280),
  (561, 640), (1123, 1280), (281, 320), (225, 256),
  (563, 640), (1127, 1280), (141, 160)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_035_cell000.1, root088_m3_q5F_vhi_035_cell000.2, root088_m3_q5F_vhi_035_cell001.1, root088_m3_q5F_vhi_035_cell001.2, root088_m3_q5F_vhi_035_cell002.1, root088_m3_q5F_vhi_035_cell002.2, root088_m3_q5F_vhi_035_cell003.1, root088_m3_q5F_vhi_035_cell003.2, root088_m3_q5F_vhi_035_cell004.1, root088_m3_q5F_vhi_035_cell004.2, root088_m3_q5F_vhi_035_cell005.1, root088_m3_q5F_vhi_035_cell005.2, root088_m3_q5F_vhi_035_cell006.1, root088_m3_q5F_vhi_035_cell006.2, root088_m3_q5F_vhi_035_cell007.1, root088_m3_q5F_vhi_035_cell007.2, root088_m3_q5F_vhi_035_cell008.1, root088_m3_q5F_vhi_035_cell008.2, root088_m3_q5F_vhi_035_cell009.1, root088_m3_q5F_vhi_035_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R000

end
