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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R002

open IK

private theorem root088_m3_q3F_zneg_009_cell000 :
    qlt (-7419, 2560) (-927, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7419, 2560) (-927, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell001 :
    qlt (-927, 320) (-741, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-927, 320) (-741, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell002 :
    qlt (-741, 256) (-1851, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-741, 256) (-1851, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell003 :
    qlt (-1851, 640) (-3699, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1851, 640) (-3699, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell004 :
    qlt (-3699, 1280) (-231, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3699, 1280) (-231, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell005 :
    qlt (-231, 80) (-3693, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-231, 80) (-3693, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell006 :
    qlt (-3693, 1280) (-369, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3693, 1280) (-369, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell007 :
    qlt (-369, 128) (-3687, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-369, 128) (-3687, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell008 :
    qlt (-3687, 1280) (-921, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3687, 1280) (-921, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell009 :
    qlt (-921, 320) (-3681, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-921, 320) (-3681, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell010 :
    qlt (-3681, 1280) (-1839, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3681, 1280) (-1839, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_009_cell011 :
    qlt (-1839, 640) (-735, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1839, 640) (-735, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-7419, 2560), (-927, 320), (-741, 256), (-1851, 640),
  (-3699, 1280), (-231, 80), (-3693, 1280), (-369, 128),
  (-3687, 1280), (-921, 320), (-3681, 1280), (-1839, 640),
  (-735, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_009_cell000.1, root088_m3_q3F_zneg_009_cell000.2, root088_m3_q3F_zneg_009_cell001.1, root088_m3_q3F_zneg_009_cell001.2, root088_m3_q3F_zneg_009_cell002.1, root088_m3_q3F_zneg_009_cell002.2, root088_m3_q3F_zneg_009_cell003.1, root088_m3_q3F_zneg_009_cell003.2, root088_m3_q3F_zneg_009_cell004.1, root088_m3_q3F_zneg_009_cell004.2, root088_m3_q3F_zneg_009_cell005.1, root088_m3_q3F_zneg_009_cell005.2, root088_m3_q3F_zneg_009_cell006.1, root088_m3_q3F_zneg_009_cell006.2, root088_m3_q3F_zneg_009_cell007.1, root088_m3_q3F_zneg_009_cell007.2, root088_m3_q3F_zneg_009_cell008.1, root088_m3_q3F_zneg_009_cell008.2, root088_m3_q3F_zneg_009_cell009.1, root088_m3_q3F_zneg_009_cell009.2, root088_m3_q3F_zneg_009_cell010.1, root088_m3_q3F_zneg_009_cell010.2, root088_m3_q3F_zneg_009_cell011.1, root088_m3_q3F_zneg_009_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R002

end
