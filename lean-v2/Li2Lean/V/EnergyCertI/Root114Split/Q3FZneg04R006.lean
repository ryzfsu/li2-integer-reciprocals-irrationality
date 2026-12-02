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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R006

open IK

private theorem root088_m3_q3F_zneg_034_cell000 :
    qlt (-171, 80) (-273, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-171, 80) (-273, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell001 :
    qlt (-273, 128) (-681, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-273, 128) (-681, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell002 :
    qlt (-681, 320) (-1359, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-681, 320) (-1359, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell003 :
    qlt (-1359, 640) (-339, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1359, 640) (-339, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell004 :
    qlt (-339, 160) (-1353, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-339, 160) (-1353, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell005 :
    qlt (-1353, 640) (-135, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1353, 640) (-135, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell006 :
    qlt (-135, 64) (-1347, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-135, 64) (-1347, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell007 :
    qlt (-1347, 640) (-21, 10) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1347, 640) (-21, 10)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell008 :
    qlt (-21, 10) (-1341, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-21, 10) (-1341, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell009 :
    qlt (-1341, 640) (-669, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1341, 640) (-669, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell010 :
    qlt (-669, 320) (-267, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-669, 320) (-267, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_034_cell011 :
    qlt (-267, 128) (-333, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-267, 128) (-333, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-171, 80), (-273, 128), (-681, 320), (-1359, 640),
  (-339, 160), (-1353, 640), (-135, 64), (-1347, 640),
  (-21, 10), (-1341, 640), (-669, 320), (-267, 128),
  (-333, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_034_cell000.1, root088_m3_q3F_zneg_034_cell000.2, root088_m3_q3F_zneg_034_cell001.1, root088_m3_q3F_zneg_034_cell001.2, root088_m3_q3F_zneg_034_cell002.1, root088_m3_q3F_zneg_034_cell002.2, root088_m3_q3F_zneg_034_cell003.1, root088_m3_q3F_zneg_034_cell003.2, root088_m3_q3F_zneg_034_cell004.1, root088_m3_q3F_zneg_034_cell004.2, root088_m3_q3F_zneg_034_cell005.1, root088_m3_q3F_zneg_034_cell005.2, root088_m3_q3F_zneg_034_cell006.1, root088_m3_q3F_zneg_034_cell006.2, root088_m3_q3F_zneg_034_cell007.1, root088_m3_q3F_zneg_034_cell007.2, root088_m3_q3F_zneg_034_cell008.1, root088_m3_q3F_zneg_034_cell008.2, root088_m3_q3F_zneg_034_cell009.1, root088_m3_q3F_zneg_034_cell009.2, root088_m3_q3F_zneg_034_cell010.1, root088_m3_q3F_zneg_034_cell010.2, root088_m3_q3F_zneg_034_cell011.1, root088_m3_q3F_zneg_034_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R006

end
