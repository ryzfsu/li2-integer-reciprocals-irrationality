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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R005

open IK

private theorem root088_m3_q3F_zneg_012_cell000 :
    qlt (-3603, 1280) (-45, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3603, 1280) (-45, 16)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell001 :
    qlt (-45, 16) (-3597, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-45, 16) (-3597, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell002 :
    qlt (-3597, 1280) (-1797, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3597, 1280) (-1797, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell003 :
    qlt (-1797, 640) (-3591, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1797, 640) (-3591, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell004 :
    qlt (-3591, 1280) (-897, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3591, 1280) (-897, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell005 :
    qlt (-897, 320) (-717, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-897, 320) (-717, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell006 :
    qlt (-717, 256) (-1791, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-717, 256) (-1791, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell007 :
    qlt (-1791, 640) (-3579, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1791, 640) (-3579, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell008 :
    qlt (-3579, 1280) (-447, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3579, 1280) (-447, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell009 :
    qlt (-447, 160) (-3573, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-447, 160) (-3573, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell010 :
    qlt (-3573, 1280) (-357, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3573, 1280) (-357, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_012_cell011 :
    qlt (-357, 128) (-3567, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-357, 128) (-3567, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3603, 1280), (-45, 16), (-3597, 1280), (-1797, 640),
  (-3591, 1280), (-897, 320), (-717, 256), (-1791, 640),
  (-3579, 1280), (-447, 160), (-3573, 1280), (-357, 128),
  (-3567, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_012_cell000.1, root088_m3_q3F_zneg_012_cell000.2, root088_m3_q3F_zneg_012_cell001.1, root088_m3_q3F_zneg_012_cell001.2, root088_m3_q3F_zneg_012_cell002.1, root088_m3_q3F_zneg_012_cell002.2, root088_m3_q3F_zneg_012_cell003.1, root088_m3_q3F_zneg_012_cell003.2, root088_m3_q3F_zneg_012_cell004.1, root088_m3_q3F_zneg_012_cell004.2, root088_m3_q3F_zneg_012_cell005.1, root088_m3_q3F_zneg_012_cell005.2, root088_m3_q3F_zneg_012_cell006.1, root088_m3_q3F_zneg_012_cell006.2, root088_m3_q3F_zneg_012_cell007.1, root088_m3_q3F_zneg_012_cell007.2, root088_m3_q3F_zneg_012_cell008.1, root088_m3_q3F_zneg_012_cell008.2, root088_m3_q3F_zneg_012_cell009.1, root088_m3_q3F_zneg_012_cell009.2, root088_m3_q3F_zneg_012_cell010.1, root088_m3_q3F_zneg_012_cell010.2, root088_m3_q3F_zneg_012_cell011.1, root088_m3_q3F_zneg_012_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R005

end
