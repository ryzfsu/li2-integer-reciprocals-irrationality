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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R004

open IK

private theorem root088_m3_q3F_zneg_039_cell000 :
    qlt (-297, 160) (-237, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-297, 160) (-237, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell001 :
    qlt (-237, 128) (-591, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-237, 128) (-591, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell002 :
    qlt (-591, 320) (-1179, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-591, 320) (-1179, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell003 :
    qlt (-1179, 640) (-147, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1179, 640) (-147, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell004 :
    qlt (-147, 80) (-1173, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-147, 80) (-1173, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell005 :
    qlt (-1173, 640) (-117, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1173, 640) (-117, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell006 :
    qlt (-117, 64) (-1167, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-117, 64) (-1167, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell007 :
    qlt (-1167, 640) (-291, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1167, 640) (-291, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell008 :
    qlt (-291, 160) (-1161, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-291, 160) (-1161, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell009 :
    qlt (-1161, 640) (-579, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1161, 640) (-579, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell010 :
    qlt (-579, 320) (-231, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-579, 320) (-231, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_039_cell011 :
    qlt (-231, 128) (-9, 5) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-231, 128) (-9, 5)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-297, 160), (-237, 128), (-591, 320), (-1179, 640),
  (-147, 80), (-1173, 640), (-117, 64), (-1167, 640),
  (-291, 160), (-1161, 640), (-579, 320), (-231, 128),
  (-9, 5)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_039_cell000.1, root088_m3_q3F_zneg_039_cell000.2, root088_m3_q3F_zneg_039_cell001.1, root088_m3_q3F_zneg_039_cell001.2, root088_m3_q3F_zneg_039_cell002.1, root088_m3_q3F_zneg_039_cell002.2, root088_m3_q3F_zneg_039_cell003.1, root088_m3_q3F_zneg_039_cell003.2, root088_m3_q3F_zneg_039_cell004.1, root088_m3_q3F_zneg_039_cell004.2, root088_m3_q3F_zneg_039_cell005.1, root088_m3_q3F_zneg_039_cell005.2, root088_m3_q3F_zneg_039_cell006.1, root088_m3_q3F_zneg_039_cell006.2, root088_m3_q3F_zneg_039_cell007.1, root088_m3_q3F_zneg_039_cell007.2, root088_m3_q3F_zneg_039_cell008.1, root088_m3_q3F_zneg_039_cell008.2, root088_m3_q3F_zneg_039_cell009.1, root088_m3_q3F_zneg_039_cell009.2, root088_m3_q3F_zneg_039_cell010.1, root088_m3_q3F_zneg_039_cell010.2, root088_m3_q3F_zneg_039_cell011.1, root088_m3_q3F_zneg_039_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R004

end
