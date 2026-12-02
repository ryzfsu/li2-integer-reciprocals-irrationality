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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo09R001

open IK

private theorem root088_m3_q3F_vlo_064_cell000 :
    qlt (37357, 64000) (74863, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (37357, 64000) (74863, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell001 :
    qlt (74863, 128000) (18753, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (74863, 128000) (18753, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell002 :
    qlt (18753, 32000) (75161, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (18753, 32000) (75161, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell003 :
    qlt (75161, 128000) (7531, 12800) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (75161, 128000) (7531, 12800)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell004 :
    qlt (7531, 12800) (75459, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7531, 12800) (75459, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell005 :
    qlt (75459, 128000) (9451, 16000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (75459, 128000) (9451, 16000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell006 :
    qlt (9451, 16000) (75757, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (9451, 16000) (75757, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell007 :
    qlt (75757, 128000) (37953, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (75757, 128000) (37953, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell008 :
    qlt (37953, 64000) (15211, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (37953, 64000) (15211, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_064_cell009 :
    qlt (15211, 25600) (19051, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (15211, 25600) (19051, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (37357, 64000), (74863, 128000), (18753, 32000), (75161, 128000),
  (7531, 12800), (75459, 128000), (9451, 16000), (75757, 128000),
  (37953, 64000), (15211, 25600), (19051, 32000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_064_cell000.1, root088_m3_q3F_vlo_064_cell000.2, root088_m3_q3F_vlo_064_cell001.1, root088_m3_q3F_vlo_064_cell001.2, root088_m3_q3F_vlo_064_cell002.1, root088_m3_q3F_vlo_064_cell002.2, root088_m3_q3F_vlo_064_cell003.1, root088_m3_q3F_vlo_064_cell003.2, root088_m3_q3F_vlo_064_cell004.1, root088_m3_q3F_vlo_064_cell004.2, root088_m3_q3F_vlo_064_cell005.1, root088_m3_q3F_vlo_064_cell005.2, root088_m3_q3F_vlo_064_cell006.1, root088_m3_q3F_vlo_064_cell006.2, root088_m3_q3F_vlo_064_cell007.1, root088_m3_q3F_vlo_064_cell007.2, root088_m3_q3F_vlo_064_cell008.1, root088_m3_q3F_vlo_064_cell008.2, root088_m3_q3F_vlo_064_cell009.1, root088_m3_q3F_vlo_064_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo09R001

end
