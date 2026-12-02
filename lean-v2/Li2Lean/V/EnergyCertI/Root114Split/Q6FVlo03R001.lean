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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R001

open IK

private theorem root088_m3_q6F_vlo_022_cell000 :
    qlt (16753, 128000) (6731, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (16753, 128000) (6731, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell001 :
    qlt (6731, 51200) (8451, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6731, 51200) (8451, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell002 :
    qlt (8451, 64000) (33953, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (8451, 64000) (33953, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell003 :
    qlt (33953, 256000) (17051, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (33953, 256000) (17051, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell004 :
    qlt (17051, 128000) (34251, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (17051, 128000) (34251, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell005 :
    qlt (34251, 256000) (43, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (34251, 256000) (43, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell006 :
    qlt (43, 320) (34549, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (43, 320) (34549, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell007 :
    qlt (34549, 256000) (17349, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (34549, 256000) (17349, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell008 :
    qlt (17349, 128000) (34847, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (17349, 128000) (34847, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_022_cell009 :
    qlt (34847, 256000) (8749, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (34847, 256000) (8749, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (16753, 128000), (6731, 51200), (8451, 64000), (33953, 256000),
  (17051, 128000), (34251, 256000), (43, 320), (34549, 256000),
  (17349, 128000), (34847, 256000), (8749, 64000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_022_cell000.1, root088_m3_q6F_vlo_022_cell000.2, root088_m3_q6F_vlo_022_cell001.1, root088_m3_q6F_vlo_022_cell001.2, root088_m3_q6F_vlo_022_cell002.1, root088_m3_q6F_vlo_022_cell002.2, root088_m3_q6F_vlo_022_cell003.1, root088_m3_q6F_vlo_022_cell003.2, root088_m3_q6F_vlo_022_cell004.1, root088_m3_q6F_vlo_022_cell004.2, root088_m3_q6F_vlo_022_cell005.1, root088_m3_q6F_vlo_022_cell005.2, root088_m3_q6F_vlo_022_cell006.1, root088_m3_q6F_vlo_022_cell006.2, root088_m3_q6F_vlo_022_cell007.1, root088_m3_q6F_vlo_022_cell007.2, root088_m3_q6F_vlo_022_cell008.1, root088_m3_q6F_vlo_022_cell008.2, root088_m3_q6F_vlo_022_cell009.1, root088_m3_q6F_vlo_022_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R001

end
