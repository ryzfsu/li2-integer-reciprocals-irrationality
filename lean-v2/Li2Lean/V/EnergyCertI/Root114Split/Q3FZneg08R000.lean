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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R000

open IK

private theorem root088_m3_q3F_zneg_056_cell000 :
    qlt (-9, 10) (-573, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-9, 10) (-573, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell001 :
    qlt (-573, 640) (-57, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-573, 640) (-57, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell002 :
    qlt (-57, 64) (-567, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-57, 64) (-567, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell003 :
    qlt (-567, 640) (-141, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-567, 640) (-141, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell004 :
    qlt (-141, 160) (-561, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-141, 160) (-561, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell005 :
    qlt (-561, 640) (-279, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-561, 640) (-279, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell006 :
    qlt (-279, 320) (-111, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-279, 320) (-111, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell007 :
    qlt (-111, 128) (-69, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-111, 128) (-69, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell008 :
    qlt (-69, 80) (-549, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-69, 80) (-549, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell009 :
    qlt (-549, 640) (-273, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-549, 640) (-273, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell010 :
    qlt (-273, 320) (-543, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-273, 320) (-543, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_056_cell011 :
    qlt (-543, 640) (-27, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-543, 640) (-27, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-9, 10), (-573, 640), (-57, 64), (-567, 640),
  (-141, 160), (-561, 640), (-279, 320), (-111, 128),
  (-69, 80), (-549, 640), (-273, 320), (-543, 640),
  (-27, 32)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_056_cell000.1, root088_m3_q3F_zneg_056_cell000.2, root088_m3_q3F_zneg_056_cell001.1, root088_m3_q3F_zneg_056_cell001.2, root088_m3_q3F_zneg_056_cell002.1, root088_m3_q3F_zneg_056_cell002.2, root088_m3_q3F_zneg_056_cell003.1, root088_m3_q3F_zneg_056_cell003.2, root088_m3_q3F_zneg_056_cell004.1, root088_m3_q3F_zneg_056_cell004.2, root088_m3_q3F_zneg_056_cell005.1, root088_m3_q3F_zneg_056_cell005.2, root088_m3_q3F_zneg_056_cell006.1, root088_m3_q3F_zneg_056_cell006.2, root088_m3_q3F_zneg_056_cell007.1, root088_m3_q3F_zneg_056_cell007.2, root088_m3_q3F_zneg_056_cell008.1, root088_m3_q3F_zneg_056_cell008.2, root088_m3_q3F_zneg_056_cell009.1, root088_m3_q3F_zneg_056_cell009.2, root088_m3_q3F_zneg_056_cell010.1, root088_m3_q3F_zneg_056_cell010.2, root088_m3_q3F_zneg_056_cell011.1, root088_m3_q3F_zneg_056_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R000

end
