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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi07R006

open IK

private theorem root088_m3_q3F_vhi_055_cell000 :
    qlt (2493, 2560) (1247, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2493, 2560) (1247, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell001 :
    qlt (1247, 1280) (499, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1247, 1280) (499, 512)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell002 :
    qlt (499, 512) (39, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (499, 512) (39, 40)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell003 :
    qlt (39, 40) (2497, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (39, 40) (2497, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell004 :
    qlt (2497, 2560) (1249, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2497, 2560) (1249, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell005 :
    qlt (1249, 1280) (2499, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1249, 1280) (2499, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell006 :
    qlt (2499, 2560) (125, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2499, 2560) (125, 128)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell007 :
    qlt (125, 128) (2501, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (125, 128) (2501, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell008 :
    qlt (2501, 2560) (1251, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2501, 2560) (1251, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_055_cell009 :
    qlt (1251, 1280) (2503, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1251, 1280) (2503, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (2493, 2560), (1247, 1280), (499, 512), (39, 40),
  (2497, 2560), (1249, 1280), (2499, 2560), (125, 128),
  (2501, 2560), (1251, 1280), (2503, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_055_cell000.1, root088_m3_q3F_vhi_055_cell000.2, root088_m3_q3F_vhi_055_cell001.1, root088_m3_q3F_vhi_055_cell001.2, root088_m3_q3F_vhi_055_cell002.1, root088_m3_q3F_vhi_055_cell002.2, root088_m3_q3F_vhi_055_cell003.1, root088_m3_q3F_vhi_055_cell003.2, root088_m3_q3F_vhi_055_cell004.1, root088_m3_q3F_vhi_055_cell004.2, root088_m3_q3F_vhi_055_cell005.1, root088_m3_q3F_vhi_055_cell005.2, root088_m3_q3F_vhi_055_cell006.1, root088_m3_q3F_vhi_055_cell006.2, root088_m3_q3F_vhi_055_cell007.1, root088_m3_q3F_vhi_055_cell007.2, root088_m3_q3F_vhi_055_cell008.1, root088_m3_q3F_vhi_055_cell008.2, root088_m3_q3F_vhi_055_cell009.1, root088_m3_q3F_vhi_055_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi07R006

end
