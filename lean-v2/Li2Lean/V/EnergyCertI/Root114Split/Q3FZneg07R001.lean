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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R001

open IK

private theorem root088_m3_q3F_zneg_050_cell000 :
    qlt (-99, 80) (-789, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-99, 80) (-789, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell001 :
    qlt (-789, 640) (-393, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-789, 640) (-393, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell002 :
    qlt (-393, 320) (-783, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-393, 320) (-783, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell003 :
    qlt (-783, 640) (-39, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-783, 640) (-39, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell004 :
    qlt (-39, 32) (-777, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-39, 32) (-777, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell005 :
    qlt (-777, 640) (-387, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-777, 640) (-387, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell006 :
    qlt (-387, 320) (-771, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-387, 320) (-771, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell007 :
    qlt (-771, 640) (-6, 5) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-771, 640) (-6, 5)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell008 :
    qlt (-6, 5) (-153, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-6, 5) (-153, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell009 :
    qlt (-153, 128) (-381, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-153, 128) (-381, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell010 :
    qlt (-381, 320) (-759, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-381, 320) (-759, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_050_cell011 :
    qlt (-759, 640) (-189, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-759, 640) (-189, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-99, 80), (-789, 640), (-393, 320), (-783, 640),
  (-39, 32), (-777, 640), (-387, 320), (-771, 640),
  (-6, 5), (-153, 128), (-381, 320), (-759, 640),
  (-189, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_050_cell000.1, root088_m3_q3F_zneg_050_cell000.2, root088_m3_q3F_zneg_050_cell001.1, root088_m3_q3F_zneg_050_cell001.2, root088_m3_q3F_zneg_050_cell002.1, root088_m3_q3F_zneg_050_cell002.2, root088_m3_q3F_zneg_050_cell003.1, root088_m3_q3F_zneg_050_cell003.2, root088_m3_q3F_zneg_050_cell004.1, root088_m3_q3F_zneg_050_cell004.2, root088_m3_q3F_zneg_050_cell005.1, root088_m3_q3F_zneg_050_cell005.2, root088_m3_q3F_zneg_050_cell006.1, root088_m3_q3F_zneg_050_cell006.2, root088_m3_q3F_zneg_050_cell007.1, root088_m3_q3F_zneg_050_cell007.2, root088_m3_q3F_zneg_050_cell008.1, root088_m3_q3F_zneg_050_cell008.2, root088_m3_q3F_zneg_050_cell009.1, root088_m3_q3F_zneg_050_cell009.2, root088_m3_q3F_zneg_050_cell010.1, root088_m3_q3F_zneg_050_cell010.2, root088_m3_q3F_zneg_050_cell011.1, root088_m3_q3F_zneg_050_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R001

end
