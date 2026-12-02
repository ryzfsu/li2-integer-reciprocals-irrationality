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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R003

open IK

private theorem root088_m3_q3F_zneg_045_cell000 :
    qlt (-243, 160) (-969, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-243, 160) (-969, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell001 :
    qlt (-969, 640) (-483, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-969, 640) (-483, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell002 :
    qlt (-483, 320) (-963, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-483, 320) (-963, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell003 :
    qlt (-963, 640) (-3, 2) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-963, 640) (-3, 2)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell004 :
    qlt (-3, 2) (-957, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3, 2) (-957, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell005 :
    qlt (-957, 640) (-477, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-957, 640) (-477, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell006 :
    qlt (-477, 320) (-951, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-477, 320) (-951, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell007 :
    qlt (-951, 640) (-237, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-951, 640) (-237, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell008 :
    qlt (-237, 160) (-189, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-237, 160) (-189, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell009 :
    qlt (-189, 128) (-471, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-189, 128) (-471, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell010 :
    qlt (-471, 320) (-939, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-471, 320) (-939, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_045_cell011 :
    qlt (-939, 640) (-117, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-939, 640) (-117, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-243, 160), (-969, 640), (-483, 320), (-963, 640),
  (-3, 2), (-957, 640), (-477, 320), (-951, 640),
  (-237, 160), (-189, 128), (-471, 320), (-939, 640),
  (-117, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_045_cell000.1, root088_m3_q3F_zneg_045_cell000.2, root088_m3_q3F_zneg_045_cell001.1, root088_m3_q3F_zneg_045_cell001.2, root088_m3_q3F_zneg_045_cell002.1, root088_m3_q3F_zneg_045_cell002.2, root088_m3_q3F_zneg_045_cell003.1, root088_m3_q3F_zneg_045_cell003.2, root088_m3_q3F_zneg_045_cell004.1, root088_m3_q3F_zneg_045_cell004.2, root088_m3_q3F_zneg_045_cell005.1, root088_m3_q3F_zneg_045_cell005.2, root088_m3_q3F_zneg_045_cell006.1, root088_m3_q3F_zneg_045_cell006.2, root088_m3_q3F_zneg_045_cell007.1, root088_m3_q3F_zneg_045_cell007.2, root088_m3_q3F_zneg_045_cell008.1, root088_m3_q3F_zneg_045_cell008.2, root088_m3_q3F_zneg_045_cell009.1, root088_m3_q3F_zneg_045_cell009.2, root088_m3_q3F_zneg_045_cell010.1, root088_m3_q3F_zneg_045_cell010.2, root088_m3_q3F_zneg_045_cell011.1, root088_m3_q3F_zneg_045_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R003

end
