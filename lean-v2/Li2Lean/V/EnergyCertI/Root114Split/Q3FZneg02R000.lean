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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R000

open IK

private theorem root088_m3_q3F_zneg_014_cell000 :
    qlt (-3531, 1280) (-441, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3531, 1280) (-441, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell001 :
    qlt (-441, 160) (-705, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-441, 160) (-705, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell002 :
    qlt (-705, 256) (-1761, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-705, 256) (-1761, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell003 :
    qlt (-1761, 640) (-3519, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1761, 640) (-3519, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell004 :
    qlt (-3519, 1280) (-879, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3519, 1280) (-879, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell005 :
    qlt (-879, 320) (-3513, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-879, 320) (-3513, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell006 :
    qlt (-3513, 1280) (-351, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3513, 1280) (-351, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell007 :
    qlt (-351, 128) (-3507, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-351, 128) (-3507, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell008 :
    qlt (-3507, 1280) (-219, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3507, 1280) (-219, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell009 :
    qlt (-219, 80) (-3501, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-219, 80) (-3501, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell010 :
    qlt (-3501, 1280) (-1749, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3501, 1280) (-1749, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_014_cell011 :
    qlt (-1749, 640) (-699, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1749, 640) (-699, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3531, 1280), (-441, 160), (-705, 256), (-1761, 640),
  (-3519, 1280), (-879, 320), (-3513, 1280), (-351, 128),
  (-3507, 1280), (-219, 80), (-3501, 1280), (-1749, 640),
  (-699, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_014_cell000.1, root088_m3_q3F_zneg_014_cell000.2, root088_m3_q3F_zneg_014_cell001.1, root088_m3_q3F_zneg_014_cell001.2, root088_m3_q3F_zneg_014_cell002.1, root088_m3_q3F_zneg_014_cell002.2, root088_m3_q3F_zneg_014_cell003.1, root088_m3_q3F_zneg_014_cell003.2, root088_m3_q3F_zneg_014_cell004.1, root088_m3_q3F_zneg_014_cell004.2, root088_m3_q3F_zneg_014_cell005.1, root088_m3_q3F_zneg_014_cell005.2, root088_m3_q3F_zneg_014_cell006.1, root088_m3_q3F_zneg_014_cell006.2, root088_m3_q3F_zneg_014_cell007.1, root088_m3_q3F_zneg_014_cell007.2, root088_m3_q3F_zneg_014_cell008.1, root088_m3_q3F_zneg_014_cell008.2, root088_m3_q3F_zneg_014_cell009.1, root088_m3_q3F_zneg_014_cell009.2, root088_m3_q3F_zneg_014_cell010.1, root088_m3_q3F_zneg_014_cell010.2, root088_m3_q3F_zneg_014_cell011.1, root088_m3_q3F_zneg_014_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R000

end
