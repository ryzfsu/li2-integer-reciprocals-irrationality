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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R000

open IK

private theorem root088_m3_q3F_zneg_028_cell000 :
    qlt (-3027, 1280) (-189, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3027, 1280) (-189, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell001 :
    qlt (-189, 80) (-3021, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-189, 80) (-3021, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell002 :
    qlt (-3021, 1280) (-1509, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3021, 1280) (-1509, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell003 :
    qlt (-1509, 640) (-603, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1509, 640) (-603, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell004 :
    qlt (-603, 256) (-753, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-603, 256) (-753, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell005 :
    qlt (-753, 320) (-3009, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-753, 320) (-3009, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell006 :
    qlt (-3009, 1280) (-1503, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3009, 1280) (-1503, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell007 :
    qlt (-1503, 640) (-3003, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1503, 640) (-3003, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell008 :
    qlt (-3003, 1280) (-75, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3003, 1280) (-75, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell009 :
    qlt (-75, 32) (-2997, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-75, 32) (-2997, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell010 :
    qlt (-2997, 1280) (-1497, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2997, 1280) (-1497, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_028_cell011 :
    qlt (-1497, 640) (-2991, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1497, 640) (-2991, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3027, 1280), (-189, 80), (-3021, 1280), (-1509, 640),
  (-603, 256), (-753, 320), (-3009, 1280), (-1503, 640),
  (-3003, 1280), (-75, 32), (-2997, 1280), (-1497, 640),
  (-2991, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_028_cell000.1, root088_m3_q3F_zneg_028_cell000.2, root088_m3_q3F_zneg_028_cell001.1, root088_m3_q3F_zneg_028_cell001.2, root088_m3_q3F_zneg_028_cell002.1, root088_m3_q3F_zneg_028_cell002.2, root088_m3_q3F_zneg_028_cell003.1, root088_m3_q3F_zneg_028_cell003.2, root088_m3_q3F_zneg_028_cell004.1, root088_m3_q3F_zneg_028_cell004.2, root088_m3_q3F_zneg_028_cell005.1, root088_m3_q3F_zneg_028_cell005.2, root088_m3_q3F_zneg_028_cell006.1, root088_m3_q3F_zneg_028_cell006.2, root088_m3_q3F_zneg_028_cell007.1, root088_m3_q3F_zneg_028_cell007.2, root088_m3_q3F_zneg_028_cell008.1, root088_m3_q3F_zneg_028_cell008.2, root088_m3_q3F_zneg_028_cell009.1, root088_m3_q3F_zneg_028_cell009.2, root088_m3_q3F_zneg_028_cell010.1, root088_m3_q3F_zneg_028_cell010.2, root088_m3_q3F_zneg_028_cell011.1, root088_m3_q3F_zneg_028_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R000

end
