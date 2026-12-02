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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R006

open IK

private theorem root088_m3_q3F_zneg_020_cell000 :
    qlt (-663, 256) (-207, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-663, 256) (-207, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell001 :
    qlt (-207, 80) (-3309, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-207, 80) (-3309, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell002 :
    qlt (-3309, 1280) (-1653, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3309, 1280) (-1653, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell003 :
    qlt (-1653, 640) (-3303, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1653, 640) (-3303, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell004 :
    qlt (-3303, 1280) (-165, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3303, 1280) (-165, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell005 :
    qlt (-165, 64) (-3297, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-165, 64) (-3297, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell006 :
    qlt (-3297, 1280) (-1647, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3297, 1280) (-1647, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell007 :
    qlt (-1647, 640) (-3291, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1647, 640) (-3291, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell008 :
    qlt (-3291, 1280) (-411, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3291, 1280) (-411, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell009 :
    qlt (-411, 160) (-657, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-411, 160) (-657, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell010 :
    qlt (-657, 256) (-1641, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-657, 256) (-1641, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_020_cell011 :
    qlt (-1641, 640) (-3279, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1641, 640) (-3279, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-663, 256), (-207, 80), (-3309, 1280), (-1653, 640),
  (-3303, 1280), (-165, 64), (-3297, 1280), (-1647, 640),
  (-3291, 1280), (-411, 160), (-657, 256), (-1641, 640),
  (-3279, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_020_cell000.1, root088_m3_q3F_zneg_020_cell000.2, root088_m3_q3F_zneg_020_cell001.1, root088_m3_q3F_zneg_020_cell001.2, root088_m3_q3F_zneg_020_cell002.1, root088_m3_q3F_zneg_020_cell002.2, root088_m3_q3F_zneg_020_cell003.1, root088_m3_q3F_zneg_020_cell003.2, root088_m3_q3F_zneg_020_cell004.1, root088_m3_q3F_zneg_020_cell004.2, root088_m3_q3F_zneg_020_cell005.1, root088_m3_q3F_zneg_020_cell005.2, root088_m3_q3F_zneg_020_cell006.1, root088_m3_q3F_zneg_020_cell006.2, root088_m3_q3F_zneg_020_cell007.1, root088_m3_q3F_zneg_020_cell007.2, root088_m3_q3F_zneg_020_cell008.1, root088_m3_q3F_zneg_020_cell008.2, root088_m3_q3F_zneg_020_cell009.1, root088_m3_q3F_zneg_020_cell009.2, root088_m3_q3F_zneg_020_cell010.1, root088_m3_q3F_zneg_020_cell010.2, root088_m3_q3F_zneg_020_cell011.1, root088_m3_q3F_zneg_020_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R006

end
