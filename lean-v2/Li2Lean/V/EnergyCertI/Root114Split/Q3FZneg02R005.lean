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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R005

open IK

private theorem root088_m3_q3F_zneg_019_cell000 :
    qlt (-3351, 1280) (-837, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3351, 1280) (-837, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell001 :
    qlt (-837, 320) (-669, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-837, 320) (-669, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell002 :
    qlt (-669, 256) (-1671, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-669, 256) (-1671, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell003 :
    qlt (-1671, 640) (-3339, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1671, 640) (-3339, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell004 :
    qlt (-3339, 1280) (-417, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3339, 1280) (-417, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell005 :
    qlt (-417, 160) (-3333, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-417, 160) (-3333, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell006 :
    qlt (-3333, 1280) (-333, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3333, 1280) (-333, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell007 :
    qlt (-333, 128) (-3327, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-333, 128) (-3327, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell008 :
    qlt (-3327, 1280) (-831, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3327, 1280) (-831, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell009 :
    qlt (-831, 320) (-3321, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-831, 320) (-3321, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell010 :
    qlt (-3321, 1280) (-1659, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3321, 1280) (-1659, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_019_cell011 :
    qlt (-1659, 640) (-663, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1659, 640) (-663, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3351, 1280), (-837, 320), (-669, 256), (-1671, 640),
  (-3339, 1280), (-417, 160), (-3333, 1280), (-333, 128),
  (-3327, 1280), (-831, 320), (-3321, 1280), (-1659, 640),
  (-663, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_019_cell000.1, root088_m3_q3F_zneg_019_cell000.2, root088_m3_q3F_zneg_019_cell001.1, root088_m3_q3F_zneg_019_cell001.2, root088_m3_q3F_zneg_019_cell002.1, root088_m3_q3F_zneg_019_cell002.2, root088_m3_q3F_zneg_019_cell003.1, root088_m3_q3F_zneg_019_cell003.2, root088_m3_q3F_zneg_019_cell004.1, root088_m3_q3F_zneg_019_cell004.2, root088_m3_q3F_zneg_019_cell005.1, root088_m3_q3F_zneg_019_cell005.2, root088_m3_q3F_zneg_019_cell006.1, root088_m3_q3F_zneg_019_cell006.2, root088_m3_q3F_zneg_019_cell007.1, root088_m3_q3F_zneg_019_cell007.2, root088_m3_q3F_zneg_019_cell008.1, root088_m3_q3F_zneg_019_cell008.2, root088_m3_q3F_zneg_019_cell009.1, root088_m3_q3F_zneg_019_cell009.2, root088_m3_q3F_zneg_019_cell010.1, root088_m3_q3F_zneg_019_cell010.2, root088_m3_q3F_zneg_019_cell011.1, root088_m3_q3F_zneg_019_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R005

end
