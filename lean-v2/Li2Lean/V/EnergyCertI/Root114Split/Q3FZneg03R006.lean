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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R006

open IK

private theorem root088_m3_q3F_zneg_027_cell000 :
    qlt (-3063, 1280) (-153, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3063, 1280) (-153, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell001 :
    qlt (-153, 64) (-3057, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-153, 64) (-3057, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell002 :
    qlt (-3057, 1280) (-1527, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3057, 1280) (-1527, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell003 :
    qlt (-1527, 640) (-3051, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1527, 640) (-3051, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell004 :
    qlt (-3051, 1280) (-381, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3051, 1280) (-381, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell005 :
    qlt (-381, 160) (-609, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-381, 160) (-609, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell006 :
    qlt (-609, 256) (-1521, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-609, 256) (-1521, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell007 :
    qlt (-1521, 640) (-3039, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1521, 640) (-3039, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell008 :
    qlt (-3039, 1280) (-759, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3039, 1280) (-759, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell009 :
    qlt (-759, 320) (-3033, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-759, 320) (-3033, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell010 :
    qlt (-3033, 1280) (-303, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3033, 1280) (-303, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_027_cell011 :
    qlt (-303, 128) (-3027, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-303, 128) (-3027, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3063, 1280), (-153, 64), (-3057, 1280), (-1527, 640),
  (-3051, 1280), (-381, 160), (-609, 256), (-1521, 640),
  (-3039, 1280), (-759, 320), (-3033, 1280), (-303, 128),
  (-3027, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_027_cell000.1, root088_m3_q3F_zneg_027_cell000.2, root088_m3_q3F_zneg_027_cell001.1, root088_m3_q3F_zneg_027_cell001.2, root088_m3_q3F_zneg_027_cell002.1, root088_m3_q3F_zneg_027_cell002.2, root088_m3_q3F_zneg_027_cell003.1, root088_m3_q3F_zneg_027_cell003.2, root088_m3_q3F_zneg_027_cell004.1, root088_m3_q3F_zneg_027_cell004.2, root088_m3_q3F_zneg_027_cell005.1, root088_m3_q3F_zneg_027_cell005.2, root088_m3_q3F_zneg_027_cell006.1, root088_m3_q3F_zneg_027_cell006.2, root088_m3_q3F_zneg_027_cell007.1, root088_m3_q3F_zneg_027_cell007.2, root088_m3_q3F_zneg_027_cell008.1, root088_m3_q3F_zneg_027_cell008.2, root088_m3_q3F_zneg_027_cell009.1, root088_m3_q3F_zneg_027_cell009.2, root088_m3_q3F_zneg_027_cell010.1, root088_m3_q3F_zneg_027_cell010.2, root088_m3_q3F_zneg_027_cell011.1, root088_m3_q3F_zneg_027_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R006

end
