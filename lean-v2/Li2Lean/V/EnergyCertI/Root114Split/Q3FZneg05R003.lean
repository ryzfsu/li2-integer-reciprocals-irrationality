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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R003

open IK

private theorem root088_m3_q3F_zneg_038_cell000 :
    qlt (-153, 80) (-1221, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-153, 80) (-1221, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell001 :
    qlt (-1221, 640) (-609, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1221, 640) (-609, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell002 :
    qlt (-609, 320) (-243, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-609, 320) (-243, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell003 :
    qlt (-243, 128) (-303, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-243, 128) (-303, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell004 :
    qlt (-303, 160) (-1209, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-303, 160) (-1209, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell005 :
    qlt (-1209, 640) (-603, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1209, 640) (-603, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell006 :
    qlt (-603, 320) (-1203, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-603, 320) (-1203, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell007 :
    qlt (-1203, 640) (-15, 8) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1203, 640) (-15, 8)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell008 :
    qlt (-15, 8) (-1197, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15, 8) (-1197, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell009 :
    qlt (-1197, 640) (-597, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1197, 640) (-597, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell010 :
    qlt (-597, 320) (-1191, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-597, 320) (-1191, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_038_cell011 :
    qlt (-1191, 640) (-297, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1191, 640) (-297, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-153, 80), (-1221, 640), (-609, 320), (-243, 128),
  (-303, 160), (-1209, 640), (-603, 320), (-1203, 640),
  (-15, 8), (-1197, 640), (-597, 320), (-1191, 640),
  (-297, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_038_cell000.1, root088_m3_q3F_zneg_038_cell000.2, root088_m3_q3F_zneg_038_cell001.1, root088_m3_q3F_zneg_038_cell001.2, root088_m3_q3F_zneg_038_cell002.1, root088_m3_q3F_zneg_038_cell002.2, root088_m3_q3F_zneg_038_cell003.1, root088_m3_q3F_zneg_038_cell003.2, root088_m3_q3F_zneg_038_cell004.1, root088_m3_q3F_zneg_038_cell004.2, root088_m3_q3F_zneg_038_cell005.1, root088_m3_q3F_zneg_038_cell005.2, root088_m3_q3F_zneg_038_cell006.1, root088_m3_q3F_zneg_038_cell006.2, root088_m3_q3F_zneg_038_cell007.1, root088_m3_q3F_zneg_038_cell007.2, root088_m3_q3F_zneg_038_cell008.1, root088_m3_q3F_zneg_038_cell008.2, root088_m3_q3F_zneg_038_cell009.1, root088_m3_q3F_zneg_038_cell009.2, root088_m3_q3F_zneg_038_cell010.1, root088_m3_q3F_zneg_038_cell010.2, root088_m3_q3F_zneg_038_cell011.1, root088_m3_q3F_zneg_038_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R003

end
