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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R004

open IK

private theorem root088_m3_q3F_zneg_046_cell000 :
    qlt (-117, 80) (-933, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-117, 80) (-933, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell001 :
    qlt (-933, 640) (-93, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-933, 640) (-93, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell002 :
    qlt (-93, 64) (-927, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-93, 64) (-927, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell003 :
    qlt (-927, 640) (-231, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-927, 640) (-231, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell004 :
    qlt (-231, 160) (-921, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-231, 160) (-921, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell005 :
    qlt (-921, 640) (-459, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-921, 640) (-459, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell006 :
    qlt (-459, 320) (-183, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-459, 320) (-183, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell007 :
    qlt (-183, 128) (-57, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-183, 128) (-57, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell008 :
    qlt (-57, 40) (-909, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-57, 40) (-909, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell009 :
    qlt (-909, 640) (-453, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-909, 640) (-453, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell010 :
    qlt (-453, 320) (-903, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-453, 320) (-903, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_046_cell011 :
    qlt (-903, 640) (-45, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-903, 640) (-45, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-117, 80), (-933, 640), (-93, 64), (-927, 640),
  (-231, 160), (-921, 640), (-459, 320), (-183, 128),
  (-57, 40), (-909, 640), (-453, 320), (-903, 640),
  (-45, 32)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_046_cell000.1, root088_m3_q3F_zneg_046_cell000.2, root088_m3_q3F_zneg_046_cell001.1, root088_m3_q3F_zneg_046_cell001.2, root088_m3_q3F_zneg_046_cell002.1, root088_m3_q3F_zneg_046_cell002.2, root088_m3_q3F_zneg_046_cell003.1, root088_m3_q3F_zneg_046_cell003.2, root088_m3_q3F_zneg_046_cell004.1, root088_m3_q3F_zneg_046_cell004.2, root088_m3_q3F_zneg_046_cell005.1, root088_m3_q3F_zneg_046_cell005.2, root088_m3_q3F_zneg_046_cell006.1, root088_m3_q3F_zneg_046_cell006.2, root088_m3_q3F_zneg_046_cell007.1, root088_m3_q3F_zneg_046_cell007.2, root088_m3_q3F_zneg_046_cell008.1, root088_m3_q3F_zneg_046_cell008.2, root088_m3_q3F_zneg_046_cell009.1, root088_m3_q3F_zneg_046_cell009.2, root088_m3_q3F_zneg_046_cell010.1, root088_m3_q3F_zneg_046_cell010.2, root088_m3_q3F_zneg_046_cell011.1, root088_m3_q3F_zneg_046_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R004

end
