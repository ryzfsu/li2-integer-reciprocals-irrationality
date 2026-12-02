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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R004

open IK

private theorem root088_m3_q3F_zneg_011_cell000 :
    qlt (-3639, 1280) (-909, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3639, 1280) (-909, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell001 :
    qlt (-909, 320) (-3633, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-909, 320) (-3633, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell002 :
    qlt (-3633, 1280) (-363, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3633, 1280) (-363, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell003 :
    qlt (-363, 128) (-3627, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-363, 128) (-3627, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell004 :
    qlt (-3627, 1280) (-453, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3627, 1280) (-453, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell005 :
    qlt (-453, 160) (-3621, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-453, 160) (-3621, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell006 :
    qlt (-3621, 1280) (-1809, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3621, 1280) (-1809, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell007 :
    qlt (-1809, 640) (-723, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1809, 640) (-723, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell008 :
    qlt (-723, 256) (-903, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-723, 256) (-903, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell009 :
    qlt (-903, 320) (-3609, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-903, 320) (-3609, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell010 :
    qlt (-3609, 1280) (-1803, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3609, 1280) (-1803, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_011_cell011 :
    qlt (-1803, 640) (-3603, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1803, 640) (-3603, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3639, 1280), (-909, 320), (-3633, 1280), (-363, 128),
  (-3627, 1280), (-453, 160), (-3621, 1280), (-1809, 640),
  (-723, 256), (-903, 320), (-3609, 1280), (-1803, 640),
  (-3603, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_011_cell000.1, root088_m3_q3F_zneg_011_cell000.2, root088_m3_q3F_zneg_011_cell001.1, root088_m3_q3F_zneg_011_cell001.2, root088_m3_q3F_zneg_011_cell002.1, root088_m3_q3F_zneg_011_cell002.2, root088_m3_q3F_zneg_011_cell003.1, root088_m3_q3F_zneg_011_cell003.2, root088_m3_q3F_zneg_011_cell004.1, root088_m3_q3F_zneg_011_cell004.2, root088_m3_q3F_zneg_011_cell005.1, root088_m3_q3F_zneg_011_cell005.2, root088_m3_q3F_zneg_011_cell006.1, root088_m3_q3F_zneg_011_cell006.2, root088_m3_q3F_zneg_011_cell007.1, root088_m3_q3F_zneg_011_cell007.2, root088_m3_q3F_zneg_011_cell008.1, root088_m3_q3F_zneg_011_cell008.2, root088_m3_q3F_zneg_011_cell009.1, root088_m3_q3F_zneg_011_cell009.2, root088_m3_q3F_zneg_011_cell010.1, root088_m3_q3F_zneg_011_cell010.2, root088_m3_q3F_zneg_011_cell011.1, root088_m3_q3F_zneg_011_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R004

end
