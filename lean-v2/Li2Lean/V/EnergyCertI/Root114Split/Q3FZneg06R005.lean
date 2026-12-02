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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R005

open IK

private theorem root088_m3_q3F_zneg_047_cell000 :
    qlt (-45, 32) (-897, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-45, 32) (-897, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell001 :
    qlt (-897, 640) (-447, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-897, 640) (-447, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell002 :
    qlt (-447, 320) (-891, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-447, 320) (-891, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell003 :
    qlt (-891, 640) (-111, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-891, 640) (-111, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell004 :
    qlt (-111, 80) (-177, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-111, 80) (-177, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell005 :
    qlt (-177, 128) (-441, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-177, 128) (-441, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell006 :
    qlt (-441, 320) (-879, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-441, 320) (-879, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell007 :
    qlt (-879, 640) (-219, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-879, 640) (-219, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell008 :
    qlt (-219, 160) (-873, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-219, 160) (-873, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell009 :
    qlt (-873, 640) (-87, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-873, 640) (-87, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell010 :
    qlt (-87, 64) (-867, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-87, 64) (-867, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_047_cell011 :
    qlt (-867, 640) (-27, 20) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-867, 640) (-27, 20)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-45, 32), (-897, 640), (-447, 320), (-891, 640),
  (-111, 80), (-177, 128), (-441, 320), (-879, 640),
  (-219, 160), (-873, 640), (-87, 64), (-867, 640),
  (-27, 20)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_047_cell000.1, root088_m3_q3F_zneg_047_cell000.2, root088_m3_q3F_zneg_047_cell001.1, root088_m3_q3F_zneg_047_cell001.2, root088_m3_q3F_zneg_047_cell002.1, root088_m3_q3F_zneg_047_cell002.2, root088_m3_q3F_zneg_047_cell003.1, root088_m3_q3F_zneg_047_cell003.2, root088_m3_q3F_zneg_047_cell004.1, root088_m3_q3F_zneg_047_cell004.2, root088_m3_q3F_zneg_047_cell005.1, root088_m3_q3F_zneg_047_cell005.2, root088_m3_q3F_zneg_047_cell006.1, root088_m3_q3F_zneg_047_cell006.2, root088_m3_q3F_zneg_047_cell007.1, root088_m3_q3F_zneg_047_cell007.2, root088_m3_q3F_zneg_047_cell008.1, root088_m3_q3F_zneg_047_cell008.2, root088_m3_q3F_zneg_047_cell009.1, root088_m3_q3F_zneg_047_cell009.2, root088_m3_q3F_zneg_047_cell010.1, root088_m3_q3F_zneg_047_cell010.2, root088_m3_q3F_zneg_047_cell011.1, root088_m3_q3F_zneg_047_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R005

end
