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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R004

open IK

private theorem root088_m3_q3F_zneg_025_cell000 :
    qlt (-627, 256) (-783, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-627, 256) (-783, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell001 :
    qlt (-783, 320) (-3129, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-783, 320) (-3129, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell002 :
    qlt (-3129, 1280) (-1563, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3129, 1280) (-1563, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell003 :
    qlt (-1563, 640) (-3123, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1563, 640) (-3123, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell004 :
    qlt (-3123, 1280) (-39, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3123, 1280) (-39, 16)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell005 :
    qlt (-39, 16) (-3117, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-39, 16) (-3117, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell006 :
    qlt (-3117, 1280) (-1557, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3117, 1280) (-1557, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell007 :
    qlt (-1557, 640) (-3111, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1557, 640) (-3111, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell008 :
    qlt (-3111, 1280) (-777, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3111, 1280) (-777, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell009 :
    qlt (-777, 320) (-621, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-777, 320) (-621, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell010 :
    qlt (-621, 256) (-1551, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-621, 256) (-1551, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_025_cell011 :
    qlt (-1551, 640) (-3099, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1551, 640) (-3099, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-627, 256), (-783, 320), (-3129, 1280), (-1563, 640),
  (-3123, 1280), (-39, 16), (-3117, 1280), (-1557, 640),
  (-3111, 1280), (-777, 320), (-621, 256), (-1551, 640),
  (-3099, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_025_cell000.1, root088_m3_q3F_zneg_025_cell000.2, root088_m3_q3F_zneg_025_cell001.1, root088_m3_q3F_zneg_025_cell001.2, root088_m3_q3F_zneg_025_cell002.1, root088_m3_q3F_zneg_025_cell002.2, root088_m3_q3F_zneg_025_cell003.1, root088_m3_q3F_zneg_025_cell003.2, root088_m3_q3F_zneg_025_cell004.1, root088_m3_q3F_zneg_025_cell004.2, root088_m3_q3F_zneg_025_cell005.1, root088_m3_q3F_zneg_025_cell005.2, root088_m3_q3F_zneg_025_cell006.1, root088_m3_q3F_zneg_025_cell006.2, root088_m3_q3F_zneg_025_cell007.1, root088_m3_q3F_zneg_025_cell007.2, root088_m3_q3F_zneg_025_cell008.1, root088_m3_q3F_zneg_025_cell008.2, root088_m3_q3F_zneg_025_cell009.1, root088_m3_q3F_zneg_025_cell009.2, root088_m3_q3F_zneg_025_cell010.1, root088_m3_q3F_zneg_025_cell010.2, root088_m3_q3F_zneg_025_cell011.1, root088_m3_q3F_zneg_025_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R004

end
