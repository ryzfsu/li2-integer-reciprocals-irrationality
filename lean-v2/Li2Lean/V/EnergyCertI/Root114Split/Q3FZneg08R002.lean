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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R002

open IK

private theorem root088_m3_q3F_zneg_058_cell000 :
    qlt (-63, 80) (-501, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-63, 80) (-501, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell001 :
    qlt (-501, 640) (-249, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-501, 640) (-249, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell002 :
    qlt (-249, 320) (-99, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-249, 320) (-99, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell003 :
    qlt (-99, 128) (-123, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-99, 128) (-123, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell004 :
    qlt (-123, 160) (-489, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-123, 160) (-489, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell005 :
    qlt (-489, 640) (-243, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-489, 640) (-243, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell006 :
    qlt (-243, 320) (-483, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-243, 320) (-483, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell007 :
    qlt (-483, 640) (-3, 4) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-483, 640) (-3, 4)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell008 :
    qlt (-3, 4) (-477, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3, 4) (-477, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell009 :
    qlt (-477, 640) (-237, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-477, 640) (-237, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell010 :
    qlt (-237, 320) (-471, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-237, 320) (-471, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_058_cell011 :
    qlt (-471, 640) (-117, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-471, 640) (-117, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-63, 80), (-501, 640), (-249, 320), (-99, 128),
  (-123, 160), (-489, 640), (-243, 320), (-483, 640),
  (-3, 4), (-477, 640), (-237, 320), (-471, 640),
  (-117, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_058_cell000.1, root088_m3_q3F_zneg_058_cell000.2, root088_m3_q3F_zneg_058_cell001.1, root088_m3_q3F_zneg_058_cell001.2, root088_m3_q3F_zneg_058_cell002.1, root088_m3_q3F_zneg_058_cell002.2, root088_m3_q3F_zneg_058_cell003.1, root088_m3_q3F_zneg_058_cell003.2, root088_m3_q3F_zneg_058_cell004.1, root088_m3_q3F_zneg_058_cell004.2, root088_m3_q3F_zneg_058_cell005.1, root088_m3_q3F_zneg_058_cell005.2, root088_m3_q3F_zneg_058_cell006.1, root088_m3_q3F_zneg_058_cell006.2, root088_m3_q3F_zneg_058_cell007.1, root088_m3_q3F_zneg_058_cell007.2, root088_m3_q3F_zneg_058_cell008.1, root088_m3_q3F_zneg_058_cell008.2, root088_m3_q3F_zneg_058_cell009.1, root088_m3_q3F_zneg_058_cell009.2, root088_m3_q3F_zneg_058_cell010.1, root088_m3_q3F_zneg_058_cell010.2, root088_m3_q3F_zneg_058_cell011.1, root088_m3_q3F_zneg_058_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R002

end
