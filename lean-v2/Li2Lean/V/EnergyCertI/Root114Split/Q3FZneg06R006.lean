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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R006

open IK

private theorem root088_m3_q3F_zneg_048_cell000 :
    qlt (-27, 20) (-861, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-27, 20) (-861, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell001 :
    qlt (-861, 640) (-429, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-861, 640) (-429, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell002 :
    qlt (-429, 320) (-171, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-429, 320) (-171, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell003 :
    qlt (-171, 128) (-213, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-171, 128) (-213, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell004 :
    qlt (-213, 160) (-849, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-213, 160) (-849, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell005 :
    qlt (-849, 640) (-423, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-849, 640) (-423, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell006 :
    qlt (-423, 320) (-843, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-423, 320) (-843, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell007 :
    qlt (-843, 640) (-21, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-843, 640) (-21, 16)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell008 :
    qlt (-21, 16) (-837, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-21, 16) (-837, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell009 :
    qlt (-837, 640) (-417, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-837, 640) (-417, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell010 :
    qlt (-417, 320) (-831, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-417, 320) (-831, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_048_cell011 :
    qlt (-831, 640) (-207, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-831, 640) (-207, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-27, 20), (-861, 640), (-429, 320), (-171, 128),
  (-213, 160), (-849, 640), (-423, 320), (-843, 640),
  (-21, 16), (-837, 640), (-417, 320), (-831, 640),
  (-207, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_048_cell000.1, root088_m3_q3F_zneg_048_cell000.2, root088_m3_q3F_zneg_048_cell001.1, root088_m3_q3F_zneg_048_cell001.2, root088_m3_q3F_zneg_048_cell002.1, root088_m3_q3F_zneg_048_cell002.2, root088_m3_q3F_zneg_048_cell003.1, root088_m3_q3F_zneg_048_cell003.2, root088_m3_q3F_zneg_048_cell004.1, root088_m3_q3F_zneg_048_cell004.2, root088_m3_q3F_zneg_048_cell005.1, root088_m3_q3F_zneg_048_cell005.2, root088_m3_q3F_zneg_048_cell006.1, root088_m3_q3F_zneg_048_cell006.2, root088_m3_q3F_zneg_048_cell007.1, root088_m3_q3F_zneg_048_cell007.2, root088_m3_q3F_zneg_048_cell008.1, root088_m3_q3F_zneg_048_cell008.2, root088_m3_q3F_zneg_048_cell009.1, root088_m3_q3F_zneg_048_cell009.2, root088_m3_q3F_zneg_048_cell010.1, root088_m3_q3F_zneg_048_cell010.2, root088_m3_q3F_zneg_048_cell011.1, root088_m3_q3F_zneg_048_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg06R006

end
