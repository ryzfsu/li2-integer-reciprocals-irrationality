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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R004

open IK

private theorem root088_m3_q3F_zneg_018_cell000 :
    qlt (-3387, 1280) (-423, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3387, 1280) (-423, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell001 :
    qlt (-423, 160) (-3381, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-423, 160) (-3381, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell002 :
    qlt (-3381, 1280) (-1689, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3381, 1280) (-1689, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell003 :
    qlt (-1689, 640) (-675, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1689, 640) (-675, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell004 :
    qlt (-675, 256) (-843, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-675, 256) (-843, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell005 :
    qlt (-843, 320) (-3369, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-843, 320) (-3369, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell006 :
    qlt (-3369, 1280) (-1683, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3369, 1280) (-1683, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell007 :
    qlt (-1683, 640) (-3363, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1683, 640) (-3363, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell008 :
    qlt (-3363, 1280) (-21, 8) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3363, 1280) (-21, 8)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell009 :
    qlt (-21, 8) (-3357, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-21, 8) (-3357, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell010 :
    qlt (-3357, 1280) (-1677, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3357, 1280) (-1677, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_018_cell011 :
    qlt (-1677, 640) (-3351, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1677, 640) (-3351, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3387, 1280), (-423, 160), (-3381, 1280), (-1689, 640),
  (-675, 256), (-843, 320), (-3369, 1280), (-1683, 640),
  (-3363, 1280), (-21, 8), (-3357, 1280), (-1677, 640),
  (-3351, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_018_cell000.1, root088_m3_q3F_zneg_018_cell000.2, root088_m3_q3F_zneg_018_cell001.1, root088_m3_q3F_zneg_018_cell001.2, root088_m3_q3F_zneg_018_cell002.1, root088_m3_q3F_zneg_018_cell002.2, root088_m3_q3F_zneg_018_cell003.1, root088_m3_q3F_zneg_018_cell003.2, root088_m3_q3F_zneg_018_cell004.1, root088_m3_q3F_zneg_018_cell004.2, root088_m3_q3F_zneg_018_cell005.1, root088_m3_q3F_zneg_018_cell005.2, root088_m3_q3F_zneg_018_cell006.1, root088_m3_q3F_zneg_018_cell006.2, root088_m3_q3F_zneg_018_cell007.1, root088_m3_q3F_zneg_018_cell007.2, root088_m3_q3F_zneg_018_cell008.1, root088_m3_q3F_zneg_018_cell008.2, root088_m3_q3F_zneg_018_cell009.1, root088_m3_q3F_zneg_018_cell009.2, root088_m3_q3F_zneg_018_cell010.1, root088_m3_q3F_zneg_018_cell010.2, root088_m3_q3F_zneg_018_cell011.1, root088_m3_q3F_zneg_018_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R004

end
