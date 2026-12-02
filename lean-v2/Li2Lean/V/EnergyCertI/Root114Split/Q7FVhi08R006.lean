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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi08R006

open IK

private theorem root088_m3_q7F_vhi_062_cell000 :
    qlt (5081, 5120) (2541, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5081, 5120) (2541, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell001 :
    qlt (2541, 2560) (5083, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2541, 2560) (5083, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell002 :
    qlt (5083, 5120) (1271, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5083, 5120) (1271, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell003 :
    qlt (1271, 1280) (1017, 1024) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1271, 1280) (1017, 1024)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell004 :
    qlt (1017, 1024) (2543, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1017, 1024) (2543, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell005 :
    qlt (2543, 2560) (5087, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2543, 2560) (5087, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell006 :
    qlt (5087, 5120) (159, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5087, 5120) (159, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell007 :
    qlt (159, 160) (5089, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (159, 160) (5089, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell008 :
    qlt (5089, 5120) (509, 512) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5089, 5120) (509, 512)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_062_cell009 :
    qlt (509, 512) (5091, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (509, 512) (5091, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (5081, 5120), (2541, 2560), (5083, 5120), (1271, 1280),
  (1017, 1024), (2543, 2560), (5087, 5120), (159, 160),
  (5089, 5120), (509, 512), (5091, 5120)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_062_cell000.1, root088_m3_q7F_vhi_062_cell000.2, root088_m3_q7F_vhi_062_cell001.1, root088_m3_q7F_vhi_062_cell001.2, root088_m3_q7F_vhi_062_cell002.1, root088_m3_q7F_vhi_062_cell002.2, root088_m3_q7F_vhi_062_cell003.1, root088_m3_q7F_vhi_062_cell003.2, root088_m3_q7F_vhi_062_cell004.1, root088_m3_q7F_vhi_062_cell004.2, root088_m3_q7F_vhi_062_cell005.1, root088_m3_q7F_vhi_062_cell005.2, root088_m3_q7F_vhi_062_cell006.1, root088_m3_q7F_vhi_062_cell006.2, root088_m3_q7F_vhi_062_cell007.1, root088_m3_q7F_vhi_062_cell007.2, root088_m3_q7F_vhi_062_cell008.1, root088_m3_q7F_vhi_062_cell008.2, root088_m3_q7F_vhi_062_cell009.1, root088_m3_q7F_vhi_062_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi08R006

end
