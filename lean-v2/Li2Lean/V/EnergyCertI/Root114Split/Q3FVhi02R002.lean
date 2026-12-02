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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi02R002

open IK

private theorem root088_m3_q3F_vhi_016_cell000 :
    qlt (29, 40) (929, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (29, 40) (929, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell001 :
    qlt (929, 1280) (93, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (929, 1280) (93, 128)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell002 :
    qlt (93, 128) (931, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (93, 128) (931, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell003 :
    qlt (931, 1280) (233, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (931, 1280) (233, 320)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell004 :
    qlt (233, 320) (933, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (233, 320) (933, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell005 :
    qlt (933, 1280) (467, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (933, 1280) (467, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell006 :
    qlt (467, 640) (187, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (467, 640) (187, 256)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell007 :
    qlt (187, 256) (117, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (187, 256) (117, 160)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell008 :
    qlt (117, 160) (937, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (117, 160) (937, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_016_cell009 :
    qlt (937, 1280) (469, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (937, 1280) (469, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (29, 40), (929, 1280), (93, 128), (931, 1280),
  (233, 320), (933, 1280), (467, 640), (187, 256),
  (117, 160), (937, 1280), (469, 640)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_016_cell000.1, root088_m3_q3F_vhi_016_cell000.2, root088_m3_q3F_vhi_016_cell001.1, root088_m3_q3F_vhi_016_cell001.2, root088_m3_q3F_vhi_016_cell002.1, root088_m3_q3F_vhi_016_cell002.2, root088_m3_q3F_vhi_016_cell003.1, root088_m3_q3F_vhi_016_cell003.2, root088_m3_q3F_vhi_016_cell004.1, root088_m3_q3F_vhi_016_cell004.2, root088_m3_q3F_vhi_016_cell005.1, root088_m3_q3F_vhi_016_cell005.2, root088_m3_q3F_vhi_016_cell006.1, root088_m3_q3F_vhi_016_cell006.2, root088_m3_q3F_vhi_016_cell007.1, root088_m3_q3F_vhi_016_cell007.2, root088_m3_q3F_vhi_016_cell008.1, root088_m3_q3F_vhi_016_cell008.2, root088_m3_q3F_vhi_016_cell009.1, root088_m3_q3F_vhi_016_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi02R002

end
