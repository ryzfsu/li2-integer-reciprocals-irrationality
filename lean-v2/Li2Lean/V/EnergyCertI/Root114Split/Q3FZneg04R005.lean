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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R005

open IK

private theorem root088_m3_q3F_zneg_033_cell000 :
    qlt (-351, 160) (-1401, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-351, 160) (-1401, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell001 :
    qlt (-1401, 640) (-699, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1401, 640) (-699, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell002 :
    qlt (-699, 320) (-279, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-699, 320) (-279, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell003 :
    qlt (-279, 128) (-87, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-279, 128) (-87, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell004 :
    qlt (-87, 40) (-1389, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-87, 40) (-1389, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell005 :
    qlt (-1389, 640) (-693, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1389, 640) (-693, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell006 :
    qlt (-693, 320) (-1383, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-693, 320) (-1383, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell007 :
    qlt (-1383, 640) (-69, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1383, 640) (-69, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell008 :
    qlt (-69, 32) (-1377, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-69, 32) (-1377, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell009 :
    qlt (-1377, 640) (-687, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1377, 640) (-687, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell010 :
    qlt (-687, 320) (-1371, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-687, 320) (-1371, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_033_cell011 :
    qlt (-1371, 640) (-171, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1371, 640) (-171, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-351, 160), (-1401, 640), (-699, 320), (-279, 128),
  (-87, 40), (-1389, 640), (-693, 320), (-1383, 640),
  (-69, 32), (-1377, 640), (-687, 320), (-1371, 640),
  (-171, 80)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_033_cell000.1, root088_m3_q3F_zneg_033_cell000.2, root088_m3_q3F_zneg_033_cell001.1, root088_m3_q3F_zneg_033_cell001.2, root088_m3_q3F_zneg_033_cell002.1, root088_m3_q3F_zneg_033_cell002.2, root088_m3_q3F_zneg_033_cell003.1, root088_m3_q3F_zneg_033_cell003.2, root088_m3_q3F_zneg_033_cell004.1, root088_m3_q3F_zneg_033_cell004.2, root088_m3_q3F_zneg_033_cell005.1, root088_m3_q3F_zneg_033_cell005.2, root088_m3_q3F_zneg_033_cell006.1, root088_m3_q3F_zneg_033_cell006.2, root088_m3_q3F_zneg_033_cell007.1, root088_m3_q3F_zneg_033_cell007.2, root088_m3_q3F_zneg_033_cell008.1, root088_m3_q3F_zneg_033_cell008.2, root088_m3_q3F_zneg_033_cell009.1, root088_m3_q3F_zneg_033_cell009.2, root088_m3_q3F_zneg_033_cell010.1, root088_m3_q3F_zneg_033_cell010.2, root088_m3_q3F_zneg_033_cell011.1, root088_m3_q3F_zneg_033_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg04R005

end
