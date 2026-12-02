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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo02R005

open IK

private theorem root088_m3_q3F_vlo_019_cell000 :
    qlt (5837, 51200) (14667, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (5837, 51200) (14667, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell001 :
    qlt (14667, 128000) (29483, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (14667, 128000) (29483, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell002 :
    qlt (29483, 256000) (463, 4000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (29483, 256000) (463, 4000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell003 :
    qlt (463, 4000) (29781, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (463, 4000) (29781, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell004 :
    qlt (29781, 256000) (2993, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (29781, 256000) (2993, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell005 :
    qlt (2993, 25600) (30079, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2993, 25600) (30079, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell006 :
    qlt (30079, 256000) (7557, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (30079, 256000) (7557, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell007 :
    qlt (7557, 64000) (30377, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (7557, 64000) (30377, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell008 :
    qlt (30377, 256000) (15263, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (30377, 256000) (15263, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_019_cell009 :
    qlt (15263, 128000) (1227, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (15263, 128000) (1227, 10240)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (5837, 51200), (14667, 128000), (29483, 256000), (463, 4000),
  (29781, 256000), (2993, 25600), (30079, 256000), (7557, 64000),
  (30377, 256000), (15263, 128000), (1227, 10240)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_019_cell000.1, root088_m3_q3F_vlo_019_cell000.2, root088_m3_q3F_vlo_019_cell001.1, root088_m3_q3F_vlo_019_cell001.2, root088_m3_q3F_vlo_019_cell002.1, root088_m3_q3F_vlo_019_cell002.2, root088_m3_q3F_vlo_019_cell003.1, root088_m3_q3F_vlo_019_cell003.2, root088_m3_q3F_vlo_019_cell004.1, root088_m3_q3F_vlo_019_cell004.2, root088_m3_q3F_vlo_019_cell005.1, root088_m3_q3F_vlo_019_cell005.2, root088_m3_q3F_vlo_019_cell006.1, root088_m3_q3F_vlo_019_cell006.2, root088_m3_q3F_vlo_019_cell007.1, root088_m3_q3F_vlo_019_cell007.2, root088_m3_q3F_vlo_019_cell008.1, root088_m3_q3F_vlo_019_cell008.2, root088_m3_q3F_vlo_019_cell009.1, root088_m3_q3F_vlo_019_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo02R005

end
