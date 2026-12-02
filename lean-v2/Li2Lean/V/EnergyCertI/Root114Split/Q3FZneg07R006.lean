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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R006

open IK

private theorem root088_m3_q3F_zneg_055_cell000 :
    qlt (-153, 160) (-609, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-153, 160) (-609, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell001 :
    qlt (-609, 640) (-303, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-609, 640) (-303, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell002 :
    qlt (-303, 320) (-603, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-303, 320) (-603, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell003 :
    qlt (-603, 640) (-15, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-603, 640) (-15, 16)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell004 :
    qlt (-15, 16) (-597, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15, 16) (-597, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell005 :
    qlt (-597, 640) (-297, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-597, 640) (-297, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell006 :
    qlt (-297, 320) (-591, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-297, 320) (-591, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell007 :
    qlt (-591, 640) (-147, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-591, 640) (-147, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell008 :
    qlt (-147, 160) (-117, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-147, 160) (-117, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell009 :
    qlt (-117, 128) (-291, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-117, 128) (-291, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell010 :
    qlt (-291, 320) (-579, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-291, 320) (-579, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_055_cell011 :
    qlt (-579, 640) (-9, 10) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-579, 640) (-9, 10)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-153, 160), (-609, 640), (-303, 320), (-603, 640),
  (-15, 16), (-597, 640), (-297, 320), (-591, 640),
  (-147, 160), (-117, 128), (-291, 320), (-579, 640),
  (-9, 10)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_055_cell000.1, root088_m3_q3F_zneg_055_cell000.2, root088_m3_q3F_zneg_055_cell001.1, root088_m3_q3F_zneg_055_cell001.2, root088_m3_q3F_zneg_055_cell002.1, root088_m3_q3F_zneg_055_cell002.2, root088_m3_q3F_zneg_055_cell003.1, root088_m3_q3F_zneg_055_cell003.2, root088_m3_q3F_zneg_055_cell004.1, root088_m3_q3F_zneg_055_cell004.2, root088_m3_q3F_zneg_055_cell005.1, root088_m3_q3F_zneg_055_cell005.2, root088_m3_q3F_zneg_055_cell006.1, root088_m3_q3F_zneg_055_cell006.2, root088_m3_q3F_zneg_055_cell007.1, root088_m3_q3F_zneg_055_cell007.2, root088_m3_q3F_zneg_055_cell008.1, root088_m3_q3F_zneg_055_cell008.2, root088_m3_q3F_zneg_055_cell009.1, root088_m3_q3F_zneg_055_cell009.2, root088_m3_q3F_zneg_055_cell010.1, root088_m3_q3F_zneg_055_cell010.2, root088_m3_q3F_zneg_055_cell011.1, root088_m3_q3F_zneg_055_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R006

end
