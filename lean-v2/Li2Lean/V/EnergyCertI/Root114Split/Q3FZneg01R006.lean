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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R006

open IK

private theorem root088_m3_q3F_zneg_013_cell000 :
    qlt (-3567, 1280) (-891, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3567, 1280) (-891, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell001 :
    qlt (-891, 320) (-3561, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-891, 320) (-3561, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell002 :
    qlt (-3561, 1280) (-1779, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3561, 1280) (-1779, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell003 :
    qlt (-1779, 640) (-711, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1779, 640) (-711, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell004 :
    qlt (-711, 256) (-111, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-711, 256) (-111, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell005 :
    qlt (-111, 40) (-3549, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-111, 40) (-3549, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell006 :
    qlt (-3549, 1280) (-1773, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3549, 1280) (-1773, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell007 :
    qlt (-1773, 640) (-3543, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1773, 640) (-3543, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell008 :
    qlt (-3543, 1280) (-177, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3543, 1280) (-177, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell009 :
    qlt (-177, 64) (-3537, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-177, 64) (-3537, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell010 :
    qlt (-3537, 1280) (-1767, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3537, 1280) (-1767, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_013_cell011 :
    qlt (-1767, 640) (-3531, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1767, 640) (-3531, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3567, 1280), (-891, 320), (-3561, 1280), (-1779, 640),
  (-711, 256), (-111, 40), (-3549, 1280), (-1773, 640),
  (-3543, 1280), (-177, 64), (-3537, 1280), (-1767, 640),
  (-3531, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_013_cell000.1, root088_m3_q3F_zneg_013_cell000.2, root088_m3_q3F_zneg_013_cell001.1, root088_m3_q3F_zneg_013_cell001.2, root088_m3_q3F_zneg_013_cell002.1, root088_m3_q3F_zneg_013_cell002.2, root088_m3_q3F_zneg_013_cell003.1, root088_m3_q3F_zneg_013_cell003.2, root088_m3_q3F_zneg_013_cell004.1, root088_m3_q3F_zneg_013_cell004.2, root088_m3_q3F_zneg_013_cell005.1, root088_m3_q3F_zneg_013_cell005.2, root088_m3_q3F_zneg_013_cell006.1, root088_m3_q3F_zneg_013_cell006.2, root088_m3_q3F_zneg_013_cell007.1, root088_m3_q3F_zneg_013_cell007.2, root088_m3_q3F_zneg_013_cell008.1, root088_m3_q3F_zneg_013_cell008.2, root088_m3_q3F_zneg_013_cell009.1, root088_m3_q3F_zneg_013_cell009.2, root088_m3_q3F_zneg_013_cell010.1, root088_m3_q3F_zneg_013_cell010.2, root088_m3_q3F_zneg_013_cell011.1, root088_m3_q3F_zneg_013_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R006

end
