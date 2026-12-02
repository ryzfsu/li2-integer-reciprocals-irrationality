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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi01R005

open IK

private theorem root088_m3_q3F_vhi_012_cell000 :
    qlt (111, 160) (889, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (111, 160) (889, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell001 :
    qlt (889, 1280) (89, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (889, 1280) (89, 128)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell002 :
    qlt (89, 128) (891, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (89, 128) (891, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell003 :
    qlt (891, 1280) (223, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (891, 1280) (223, 320)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell004 :
    qlt (223, 320) (893, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (223, 320) (893, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell005 :
    qlt (893, 1280) (447, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (893, 1280) (447, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell006 :
    qlt (447, 640) (179, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (447, 640) (179, 256)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell007 :
    qlt (179, 256) (7, 10) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (179, 256) (7, 10)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell008 :
    qlt (7, 10) (897, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (7, 10) (897, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_012_cell009 :
    qlt (897, 1280) (449, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (897, 1280) (449, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (111, 160), (889, 1280), (89, 128), (891, 1280),
  (223, 320), (893, 1280), (447, 640), (179, 256),
  (7, 10), (897, 1280), (449, 640)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_012_cell000.1, root088_m3_q3F_vhi_012_cell000.2, root088_m3_q3F_vhi_012_cell001.1, root088_m3_q3F_vhi_012_cell001.2, root088_m3_q3F_vhi_012_cell002.1, root088_m3_q3F_vhi_012_cell002.2, root088_m3_q3F_vhi_012_cell003.1, root088_m3_q3F_vhi_012_cell003.2, root088_m3_q3F_vhi_012_cell004.1, root088_m3_q3F_vhi_012_cell004.2, root088_m3_q3F_vhi_012_cell005.1, root088_m3_q3F_vhi_012_cell005.2, root088_m3_q3F_vhi_012_cell006.1, root088_m3_q3F_vhi_012_cell006.2, root088_m3_q3F_vhi_012_cell007.1, root088_m3_q3F_vhi_012_cell007.2, root088_m3_q3F_vhi_012_cell008.1, root088_m3_q3F_vhi_012_cell008.2, root088_m3_q3F_vhi_012_cell009.1, root088_m3_q3F_vhi_012_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi01R005

end
