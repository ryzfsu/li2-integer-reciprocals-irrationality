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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi04R004

open IK

private theorem root088_m3_q3F_vhi_032_cell000 :
    qlt (17, 20) (1089, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (17, 20) (1089, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell001 :
    qlt (1089, 1280) (109, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1089, 1280) (109, 128)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell002 :
    qlt (109, 128) (1091, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (109, 128) (1091, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell003 :
    qlt (1091, 1280) (273, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1091, 1280) (273, 320)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell004 :
    qlt (273, 320) (1093, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (273, 320) (1093, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell005 :
    qlt (1093, 1280) (547, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1093, 1280) (547, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell006 :
    qlt (547, 640) (219, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (547, 640) (219, 256)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell007 :
    qlt (219, 256) (137, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (219, 256) (137, 160)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell008 :
    qlt (137, 160) (1097, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (137, 160) (1097, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_032_cell009 :
    qlt (1097, 1280) (549, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (1097, 1280) (549, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (17, 20), (1089, 1280), (109, 128), (1091, 1280),
  (273, 320), (1093, 1280), (547, 640), (219, 256),
  (137, 160), (1097, 1280), (549, 640)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_032_cell000.1, root088_m3_q3F_vhi_032_cell000.2, root088_m3_q3F_vhi_032_cell001.1, root088_m3_q3F_vhi_032_cell001.2, root088_m3_q3F_vhi_032_cell002.1, root088_m3_q3F_vhi_032_cell002.2, root088_m3_q3F_vhi_032_cell003.1, root088_m3_q3F_vhi_032_cell003.2, root088_m3_q3F_vhi_032_cell004.1, root088_m3_q3F_vhi_032_cell004.2, root088_m3_q3F_vhi_032_cell005.1, root088_m3_q3F_vhi_032_cell005.2, root088_m3_q3F_vhi_032_cell006.1, root088_m3_q3F_vhi_032_cell006.2, root088_m3_q3F_vhi_032_cell007.1, root088_m3_q3F_vhi_032_cell007.2, root088_m3_q3F_vhi_032_cell008.1, root088_m3_q3F_vhi_032_cell008.2, root088_m3_q3F_vhi_032_cell009.1, root088_m3_q3F_vhi_032_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi04R004

end
