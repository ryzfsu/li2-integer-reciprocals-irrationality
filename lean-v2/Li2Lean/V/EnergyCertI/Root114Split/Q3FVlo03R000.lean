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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo03R000

open IK

private theorem root088_m3_q3F_vlo_021_cell000 :
    qlt (6433, 51200) (16157, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6433, 51200) (16157, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell001 :
    qlt (16157, 128000) (32463, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (16157, 128000) (32463, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell002 :
    qlt (32463, 256000) (8153, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (32463, 256000) (8153, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell003 :
    qlt (8153, 64000) (32761, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8153, 64000) (32761, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell004 :
    qlt (32761, 256000) (3291, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (32761, 256000) (3291, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell005 :
    qlt (3291, 25600) (33059, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (3291, 25600) (33059, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell006 :
    qlt (33059, 256000) (4151, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (33059, 256000) (4151, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell007 :
    qlt (4151, 32000) (33357, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (4151, 32000) (33357, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell008 :
    qlt (33357, 256000) (16753, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (33357, 256000) (16753, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_021_cell009 :
    qlt (16753, 128000) (6731, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (16753, 128000) (6731, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (6433, 51200), (16157, 128000), (32463, 256000), (8153, 64000),
  (32761, 256000), (3291, 25600), (33059, 256000), (4151, 32000),
  (33357, 256000), (16753, 128000), (6731, 51200)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_021_cell000.1, root088_m3_q3F_vlo_021_cell000.2, root088_m3_q3F_vlo_021_cell001.1, root088_m3_q3F_vlo_021_cell001.2, root088_m3_q3F_vlo_021_cell002.1, root088_m3_q3F_vlo_021_cell002.2, root088_m3_q3F_vlo_021_cell003.1, root088_m3_q3F_vlo_021_cell003.2, root088_m3_q3F_vlo_021_cell004.1, root088_m3_q3F_vlo_021_cell004.2, root088_m3_q3F_vlo_021_cell005.1, root088_m3_q3F_vlo_021_cell005.2, root088_m3_q3F_vlo_021_cell006.1, root088_m3_q3F_vlo_021_cell006.2, root088_m3_q3F_vlo_021_cell007.1, root088_m3_q3F_vlo_021_cell007.2, root088_m3_q3F_vlo_021_cell008.1, root088_m3_q3F_vlo_021_cell008.2, root088_m3_q3F_vlo_021_cell009.1, root088_m3_q3F_vlo_021_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo03R000

end
