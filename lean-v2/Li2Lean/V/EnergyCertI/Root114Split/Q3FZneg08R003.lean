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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R003

open IK

private theorem root088_m3_q3F_zneg_059_cell000 :
    qlt (-117, 160) (-93, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-117, 160) (-93, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell001 :
    qlt (-93, 128) (-231, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-93, 128) (-231, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell002 :
    qlt (-231, 320) (-459, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-231, 320) (-459, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell003 :
    qlt (-459, 640) (-57, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-459, 640) (-57, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell004 :
    qlt (-57, 80) (-453, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-57, 80) (-453, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell005 :
    qlt (-453, 640) (-45, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-453, 640) (-45, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell006 :
    qlt (-45, 64) (-447, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-45, 64) (-447, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell007 :
    qlt (-447, 640) (-111, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-447, 640) (-111, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell008 :
    qlt (-111, 160) (-441, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-111, 160) (-441, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell009 :
    qlt (-441, 640) (-219, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-441, 640) (-219, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell010 :
    qlt (-219, 320) (-87, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-219, 320) (-87, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_059_cell011 :
    qlt (-87, 128) (-27, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-87, 128) (-27, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-117, 160), (-93, 128), (-231, 320), (-459, 640),
  (-57, 80), (-453, 640), (-45, 64), (-447, 640),
  (-111, 160), (-441, 640), (-219, 320), (-87, 128),
  (-27, 40)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_059_cell000.1, root088_m3_q3F_zneg_059_cell000.2, root088_m3_q3F_zneg_059_cell001.1, root088_m3_q3F_zneg_059_cell001.2, root088_m3_q3F_zneg_059_cell002.1, root088_m3_q3F_zneg_059_cell002.2, root088_m3_q3F_zneg_059_cell003.1, root088_m3_q3F_zneg_059_cell003.2, root088_m3_q3F_zneg_059_cell004.1, root088_m3_q3F_zneg_059_cell004.2, root088_m3_q3F_zneg_059_cell005.1, root088_m3_q3F_zneg_059_cell005.2, root088_m3_q3F_zneg_059_cell006.1, root088_m3_q3F_zneg_059_cell006.2, root088_m3_q3F_zneg_059_cell007.1, root088_m3_q3F_zneg_059_cell007.2, root088_m3_q3F_zneg_059_cell008.1, root088_m3_q3F_zneg_059_cell008.2, root088_m3_q3F_zneg_059_cell009.1, root088_m3_q3F_zneg_059_cell009.2, root088_m3_q3F_zneg_059_cell010.1, root088_m3_q3F_zneg_059_cell010.2, root088_m3_q3F_zneg_059_cell011.1, root088_m3_q3F_zneg_059_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R003

end
