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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R002

open IK

private theorem root088_m3_q3F_zneg_016_cell000 :
    qlt (-3459, 1280) (-27, 10) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3459, 1280) (-27, 10)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell001 :
    qlt (-27, 10) (-3453, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-27, 10) (-3453, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell002 :
    qlt (-3453, 1280) (-345, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3453, 1280) (-345, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell003 :
    qlt (-345, 128) (-3447, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-345, 128) (-3447, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell004 :
    qlt (-3447, 1280) (-861, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3447, 1280) (-861, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell005 :
    qlt (-861, 320) (-3441, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-861, 320) (-3441, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell006 :
    qlt (-3441, 1280) (-1719, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3441, 1280) (-1719, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell007 :
    qlt (-1719, 640) (-687, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1719, 640) (-687, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell008 :
    qlt (-687, 256) (-429, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-687, 256) (-429, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell009 :
    qlt (-429, 160) (-3429, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-429, 160) (-3429, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell010 :
    qlt (-3429, 1280) (-1713, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3429, 1280) (-1713, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_016_cell011 :
    qlt (-1713, 640) (-3423, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1713, 640) (-3423, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3459, 1280), (-27, 10), (-3453, 1280), (-345, 128),
  (-3447, 1280), (-861, 320), (-3441, 1280), (-1719, 640),
  (-687, 256), (-429, 160), (-3429, 1280), (-1713, 640),
  (-3423, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_016_cell000.1, root088_m3_q3F_zneg_016_cell000.2, root088_m3_q3F_zneg_016_cell001.1, root088_m3_q3F_zneg_016_cell001.2, root088_m3_q3F_zneg_016_cell002.1, root088_m3_q3F_zneg_016_cell002.2, root088_m3_q3F_zneg_016_cell003.1, root088_m3_q3F_zneg_016_cell003.2, root088_m3_q3F_zneg_016_cell004.1, root088_m3_q3F_zneg_016_cell004.2, root088_m3_q3F_zneg_016_cell005.1, root088_m3_q3F_zneg_016_cell005.2, root088_m3_q3F_zneg_016_cell006.1, root088_m3_q3F_zneg_016_cell006.2, root088_m3_q3F_zneg_016_cell007.1, root088_m3_q3F_zneg_016_cell007.2, root088_m3_q3F_zneg_016_cell008.1, root088_m3_q3F_zneg_016_cell008.2, root088_m3_q3F_zneg_016_cell009.1, root088_m3_q3F_zneg_016_cell009.2, root088_m3_q3F_zneg_016_cell010.1, root088_m3_q3F_zneg_016_cell010.2, root088_m3_q3F_zneg_016_cell011.1, root088_m3_q3F_zneg_016_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg02R002

end
