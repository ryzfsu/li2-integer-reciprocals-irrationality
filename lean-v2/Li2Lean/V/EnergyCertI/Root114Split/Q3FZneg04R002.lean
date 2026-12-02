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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R002

open IK

private theorem root088_m3_q3F_zneg_030_cell000 :
    qlt (-591, 256) (-369, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-591, 256) (-369, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell001 :
    qlt (-369, 160) (-2949, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-369, 160) (-2949, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell002 :
    qlt (-2949, 1280) (-1473, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2949, 1280) (-1473, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell003 :
    qlt (-1473, 640) (-2943, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1473, 640) (-2943, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell004 :
    qlt (-2943, 1280) (-147, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2943, 1280) (-147, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell005 :
    qlt (-147, 64) (-2937, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-147, 64) (-2937, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell006 :
    qlt (-2937, 1280) (-1467, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2937, 1280) (-1467, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell007 :
    qlt (-1467, 640) (-2931, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1467, 640) (-2931, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell008 :
    qlt (-2931, 1280) (-183, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-2931, 1280) (-183, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell009 :
    qlt (-183, 80) (-585, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-183, 80) (-585, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell010 :
    qlt (-585, 256) (-1461, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-585, 256) (-1461, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_030_cell011 :
    qlt (-1461, 640) (-2919, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1461, 640) (-2919, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-591, 256), (-369, 160), (-2949, 1280), (-1473, 640),
  (-2943, 1280), (-147, 64), (-2937, 1280), (-1467, 640),
  (-2931, 1280), (-183, 80), (-585, 256), (-1461, 640),
  (-2919, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_030_cell000.1, root088_m3_q3F_zneg_030_cell000.2, root088_m3_q3F_zneg_030_cell001.1, root088_m3_q3F_zneg_030_cell001.2, root088_m3_q3F_zneg_030_cell002.1, root088_m3_q3F_zneg_030_cell002.2, root088_m3_q3F_zneg_030_cell003.1, root088_m3_q3F_zneg_030_cell003.2, root088_m3_q3F_zneg_030_cell004.1, root088_m3_q3F_zneg_030_cell004.2, root088_m3_q3F_zneg_030_cell005.1, root088_m3_q3F_zneg_030_cell005.2, root088_m3_q3F_zneg_030_cell006.1, root088_m3_q3F_zneg_030_cell006.2, root088_m3_q3F_zneg_030_cell007.1, root088_m3_q3F_zneg_030_cell007.2, root088_m3_q3F_zneg_030_cell008.1, root088_m3_q3F_zneg_030_cell008.2, root088_m3_q3F_zneg_030_cell009.1, root088_m3_q3F_zneg_030_cell009.2, root088_m3_q3F_zneg_030_cell010.1, root088_m3_q3F_zneg_030_cell010.2, root088_m3_q3F_zneg_030_cell011.1, root088_m3_q3F_zneg_030_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R002

end
