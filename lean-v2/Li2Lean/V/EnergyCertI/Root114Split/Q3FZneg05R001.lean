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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R001

open IK

private theorem root088_m3_q3F_zneg_036_cell000 :
    qlt (-81, 40) (-1293, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-81, 40) (-1293, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell001 :
    qlt (-1293, 640) (-129, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1293, 640) (-129, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell002 :
    qlt (-129, 64) (-1287, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-129, 64) (-1287, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell003 :
    qlt (-1287, 640) (-321, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1287, 640) (-321, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell004 :
    qlt (-321, 160) (-1281, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-321, 160) (-1281, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell005 :
    qlt (-1281, 640) (-639, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1281, 640) (-639, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell006 :
    qlt (-639, 320) (-255, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-639, 320) (-255, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell007 :
    qlt (-255, 128) (-159, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-255, 128) (-159, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell008 :
    qlt (-159, 80) (-1269, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-159, 80) (-1269, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell009 :
    qlt (-1269, 640) (-633, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1269, 640) (-633, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell010 :
    qlt (-633, 320) (-1263, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-633, 320) (-1263, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_036_cell011 :
    qlt (-1263, 640) (-63, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1263, 640) (-63, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-81, 40), (-1293, 640), (-129, 64), (-1287, 640),
  (-321, 160), (-1281, 640), (-639, 320), (-255, 128),
  (-159, 80), (-1269, 640), (-633, 320), (-1263, 640),
  (-63, 32)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_036_cell000.1, root088_m3_q3F_zneg_036_cell000.2, root088_m3_q3F_zneg_036_cell001.1, root088_m3_q3F_zneg_036_cell001.2, root088_m3_q3F_zneg_036_cell002.1, root088_m3_q3F_zneg_036_cell002.2, root088_m3_q3F_zneg_036_cell003.1, root088_m3_q3F_zneg_036_cell003.2, root088_m3_q3F_zneg_036_cell004.1, root088_m3_q3F_zneg_036_cell004.2, root088_m3_q3F_zneg_036_cell005.1, root088_m3_q3F_zneg_036_cell005.2, root088_m3_q3F_zneg_036_cell006.1, root088_m3_q3F_zneg_036_cell006.2, root088_m3_q3F_zneg_036_cell007.1, root088_m3_q3F_zneg_036_cell007.2, root088_m3_q3F_zneg_036_cell008.1, root088_m3_q3F_zneg_036_cell008.2, root088_m3_q3F_zneg_036_cell009.1, root088_m3_q3F_zneg_036_cell009.2, root088_m3_q3F_zneg_036_cell010.1, root088_m3_q3F_zneg_036_cell010.2, root088_m3_q3F_zneg_036_cell011.1, root088_m3_q3F_zneg_036_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R001

end
