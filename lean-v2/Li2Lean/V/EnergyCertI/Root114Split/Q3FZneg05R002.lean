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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R002

open IK

private theorem root088_m3_q3F_zneg_037_cell000 :
    qlt (-63, 32) (-1257, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-63, 32) (-1257, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell001 :
    qlt (-1257, 640) (-627, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1257, 640) (-627, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell002 :
    qlt (-627, 320) (-1251, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-627, 320) (-1251, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell003 :
    qlt (-1251, 640) (-39, 20) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1251, 640) (-39, 20)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell004 :
    qlt (-39, 20) (-249, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-39, 20) (-249, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell005 :
    qlt (-249, 128) (-621, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-249, 128) (-621, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell006 :
    qlt (-621, 320) (-1239, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-621, 320) (-1239, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell007 :
    qlt (-1239, 640) (-309, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1239, 640) (-309, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell008 :
    qlt (-309, 160) (-1233, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-309, 160) (-1233, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell009 :
    qlt (-1233, 640) (-123, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1233, 640) (-123, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell010 :
    qlt (-123, 64) (-1227, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-123, 64) (-1227, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_037_cell011 :
    qlt (-1227, 640) (-153, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1227, 640) (-153, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-63, 32), (-1257, 640), (-627, 320), (-1251, 640),
  (-39, 20), (-249, 128), (-621, 320), (-1239, 640),
  (-309, 160), (-1233, 640), (-123, 64), (-1227, 640),
  (-153, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_037_cell000.1, root088_m3_q3F_zneg_037_cell000.2, root088_m3_q3F_zneg_037_cell001.1, root088_m3_q3F_zneg_037_cell001.2, root088_m3_q3F_zneg_037_cell002.1, root088_m3_q3F_zneg_037_cell002.2, root088_m3_q3F_zneg_037_cell003.1, root088_m3_q3F_zneg_037_cell003.2, root088_m3_q3F_zneg_037_cell004.1, root088_m3_q3F_zneg_037_cell004.2, root088_m3_q3F_zneg_037_cell005.1, root088_m3_q3F_zneg_037_cell005.2, root088_m3_q3F_zneg_037_cell006.1, root088_m3_q3F_zneg_037_cell006.2, root088_m3_q3F_zneg_037_cell007.1, root088_m3_q3F_zneg_037_cell007.2, root088_m3_q3F_zneg_037_cell008.1, root088_m3_q3F_zneg_037_cell008.2, root088_m3_q3F_zneg_037_cell009.1, root088_m3_q3F_zneg_037_cell009.2, root088_m3_q3F_zneg_037_cell010.1, root088_m3_q3F_zneg_037_cell010.2, root088_m3_q3F_zneg_037_cell011.1, root088_m3_q3F_zneg_037_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R002

end
