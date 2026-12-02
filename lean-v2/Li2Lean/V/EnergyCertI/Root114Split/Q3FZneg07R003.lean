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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R003

open IK

private theorem root088_m3_q3F_zneg_052_cell000 :
    qlt (-9, 8) (-717, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-9, 8) (-717, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell001 :
    qlt (-717, 640) (-357, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-717, 640) (-357, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell002 :
    qlt (-357, 320) (-711, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-357, 320) (-711, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell003 :
    qlt (-711, 640) (-177, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-711, 640) (-177, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell004 :
    qlt (-177, 160) (-141, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-177, 160) (-141, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell005 :
    qlt (-141, 128) (-351, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-141, 128) (-351, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell006 :
    qlt (-351, 320) (-699, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-351, 320) (-699, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell007 :
    qlt (-699, 640) (-87, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-699, 640) (-87, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell008 :
    qlt (-87, 80) (-693, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-87, 80) (-693, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell009 :
    qlt (-693, 640) (-69, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-693, 640) (-69, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell010 :
    qlt (-69, 64) (-687, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-69, 64) (-687, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_052_cell011 :
    qlt (-687, 640) (-171, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-687, 640) (-171, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-9, 8), (-717, 640), (-357, 320), (-711, 640),
  (-177, 160), (-141, 128), (-351, 320), (-699, 640),
  (-87, 80), (-693, 640), (-69, 64), (-687, 640),
  (-171, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_052_cell000.1, root088_m3_q3F_zneg_052_cell000.2, root088_m3_q3F_zneg_052_cell001.1, root088_m3_q3F_zneg_052_cell001.2, root088_m3_q3F_zneg_052_cell002.1, root088_m3_q3F_zneg_052_cell002.2, root088_m3_q3F_zneg_052_cell003.1, root088_m3_q3F_zneg_052_cell003.2, root088_m3_q3F_zneg_052_cell004.1, root088_m3_q3F_zneg_052_cell004.2, root088_m3_q3F_zneg_052_cell005.1, root088_m3_q3F_zneg_052_cell005.2, root088_m3_q3F_zneg_052_cell006.1, root088_m3_q3F_zneg_052_cell006.2, root088_m3_q3F_zneg_052_cell007.1, root088_m3_q3F_zneg_052_cell007.2, root088_m3_q3F_zneg_052_cell008.1, root088_m3_q3F_zneg_052_cell008.2, root088_m3_q3F_zneg_052_cell009.1, root088_m3_q3F_zneg_052_cell009.2, root088_m3_q3F_zneg_052_cell010.1, root088_m3_q3F_zneg_052_cell010.2, root088_m3_q3F_zneg_052_cell011.1, root088_m3_q3F_zneg_052_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R003

end
