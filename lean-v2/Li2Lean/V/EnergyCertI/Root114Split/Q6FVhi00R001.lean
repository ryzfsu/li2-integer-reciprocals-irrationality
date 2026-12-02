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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi00R001

open IK

private theorem root088_m3_q6F_vhi_001_cell000 :
    qlt (389, 640) (779, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (389, 640) (779, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell001 :
    qlt (779, 1280) (39, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (779, 1280) (39, 64)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell002 :
    qlt (39, 64) (781, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (39, 64) (781, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell003 :
    qlt (781, 1280) (391, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (781, 1280) (391, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell004 :
    qlt (391, 640) (783, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (391, 640) (783, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell005 :
    qlt (783, 1280) (49, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (783, 1280) (49, 80)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell006 :
    qlt (49, 80) (157, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (49, 80) (157, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell007 :
    qlt (157, 256) (393, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (157, 256) (393, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell008 :
    qlt (393, 640) (787, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (393, 640) (787, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_001_cell009 :
    qlt (787, 1280) (197, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (787, 1280) (197, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (389, 640), (779, 1280), (39, 64), (781, 1280),
  (391, 640), (783, 1280), (49, 80), (157, 256),
  (393, 640), (787, 1280), (197, 320)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_001_cell000.1, root088_m3_q6F_vhi_001_cell000.2, root088_m3_q6F_vhi_001_cell001.1, root088_m3_q6F_vhi_001_cell001.2, root088_m3_q6F_vhi_001_cell002.1, root088_m3_q6F_vhi_001_cell002.2, root088_m3_q6F_vhi_001_cell003.1, root088_m3_q6F_vhi_001_cell003.2, root088_m3_q6F_vhi_001_cell004.1, root088_m3_q6F_vhi_001_cell004.2, root088_m3_q6F_vhi_001_cell005.1, root088_m3_q6F_vhi_001_cell005.2, root088_m3_q6F_vhi_001_cell006.1, root088_m3_q6F_vhi_001_cell006.2, root088_m3_q6F_vhi_001_cell007.1, root088_m3_q6F_vhi_001_cell007.2, root088_m3_q6F_vhi_001_cell008.1, root088_m3_q6F_vhi_001_cell008.2, root088_m3_q6F_vhi_001_cell009.1, root088_m3_q6F_vhi_001_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi00R001

end
