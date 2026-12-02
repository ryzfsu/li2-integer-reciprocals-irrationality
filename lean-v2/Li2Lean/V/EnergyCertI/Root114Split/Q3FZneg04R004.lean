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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R004

open IK

private theorem root088_m3_q3F_zneg_032_cell000 :
    qlt (-2871, 1280) (-717, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2871, 1280) (-717, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell001 :
    qlt (-717, 320) (-573, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-717, 320) (-573, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell002 :
    qlt (-573, 256) (-1431, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-573, 256) (-1431, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell003 :
    qlt (-1431, 640) (-357, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1431, 640) (-357, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell004 :
    qlt (-357, 160) (-285, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-357, 160) (-285, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell005 :
    qlt (-285, 128) (-711, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-285, 128) (-711, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell006 :
    qlt (-711, 320) (-1419, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-711, 320) (-1419, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell007 :
    qlt (-1419, 640) (-177, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1419, 640) (-177, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell008 :
    qlt (-177, 80) (-1413, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-177, 80) (-1413, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell009 :
    qlt (-1413, 640) (-141, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1413, 640) (-141, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell010 :
    qlt (-141, 64) (-1407, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-141, 64) (-1407, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_032_cell011 :
    qlt (-1407, 640) (-351, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1407, 640) (-351, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-2871, 1280), (-717, 320), (-573, 256), (-1431, 640),
  (-357, 160), (-285, 128), (-711, 320), (-1419, 640),
  (-177, 80), (-1413, 640), (-141, 64), (-1407, 640),
  (-351, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_032_cell000.1, root088_m3_q3F_zneg_032_cell000.2, root088_m3_q3F_zneg_032_cell001.1, root088_m3_q3F_zneg_032_cell001.2, root088_m3_q3F_zneg_032_cell002.1, root088_m3_q3F_zneg_032_cell002.2, root088_m3_q3F_zneg_032_cell003.1, root088_m3_q3F_zneg_032_cell003.2, root088_m3_q3F_zneg_032_cell004.1, root088_m3_q3F_zneg_032_cell004.2, root088_m3_q3F_zneg_032_cell005.1, root088_m3_q3F_zneg_032_cell005.2, root088_m3_q3F_zneg_032_cell006.1, root088_m3_q3F_zneg_032_cell006.2, root088_m3_q3F_zneg_032_cell007.1, root088_m3_q3F_zneg_032_cell007.2, root088_m3_q3F_zneg_032_cell008.1, root088_m3_q3F_zneg_032_cell008.2, root088_m3_q3F_zneg_032_cell009.1, root088_m3_q3F_zneg_032_cell009.2, root088_m3_q3F_zneg_032_cell010.1, root088_m3_q3F_zneg_032_cell010.2, root088_m3_q3F_zneg_032_cell011.1, root088_m3_q3F_zneg_032_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R004

end
