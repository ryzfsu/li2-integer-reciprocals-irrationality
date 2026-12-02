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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R005

open IK

private theorem root088_m3_q3F_zneg_040_cell000 :
    qlt (-9, 5) (-1149, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-9, 5) (-1149, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell001 :
    qlt (-1149, 640) (-573, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1149, 640) (-573, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell002 :
    qlt (-573, 320) (-1143, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-573, 320) (-1143, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell003 :
    qlt (-1143, 640) (-57, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1143, 640) (-57, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell004 :
    qlt (-57, 32) (-1137, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-57, 32) (-1137, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell005 :
    qlt (-1137, 640) (-567, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1137, 640) (-567, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell006 :
    qlt (-567, 320) (-1131, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-567, 320) (-1131, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell007 :
    qlt (-1131, 640) (-141, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1131, 640) (-141, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell008 :
    qlt (-141, 80) (-225, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-141, 80) (-225, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell009 :
    qlt (-225, 128) (-561, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-225, 128) (-561, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell010 :
    qlt (-561, 320) (-1119, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-561, 320) (-1119, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_040_cell011 :
    qlt (-1119, 640) (-279, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1119, 640) (-279, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-9, 5), (-1149, 640), (-573, 320), (-1143, 640),
  (-57, 32), (-1137, 640), (-567, 320), (-1131, 640),
  (-141, 80), (-225, 128), (-561, 320), (-1119, 640),
  (-279, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_040_cell000.1, root088_m3_q3F_zneg_040_cell000.2, root088_m3_q3F_zneg_040_cell001.1, root088_m3_q3F_zneg_040_cell001.2, root088_m3_q3F_zneg_040_cell002.1, root088_m3_q3F_zneg_040_cell002.2, root088_m3_q3F_zneg_040_cell003.1, root088_m3_q3F_zneg_040_cell003.2, root088_m3_q3F_zneg_040_cell004.1, root088_m3_q3F_zneg_040_cell004.2, root088_m3_q3F_zneg_040_cell005.1, root088_m3_q3F_zneg_040_cell005.2, root088_m3_q3F_zneg_040_cell006.1, root088_m3_q3F_zneg_040_cell006.2, root088_m3_q3F_zneg_040_cell007.1, root088_m3_q3F_zneg_040_cell007.2, root088_m3_q3F_zneg_040_cell008.1, root088_m3_q3F_zneg_040_cell008.2, root088_m3_q3F_zneg_040_cell009.1, root088_m3_q3F_zneg_040_cell009.2, root088_m3_q3F_zneg_040_cell010.1, root088_m3_q3F_zneg_040_cell010.2, root088_m3_q3F_zneg_040_cell011.1, root088_m3_q3F_zneg_040_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R005

end
