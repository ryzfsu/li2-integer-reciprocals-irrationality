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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R002

open IK

private theorem root088_m3_q3F_zneg_051_cell000 :
    qlt (-189, 160) (-753, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-189, 160) (-753, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell001 :
    qlt (-753, 640) (-75, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-753, 640) (-75, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell002 :
    qlt (-75, 64) (-747, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-75, 64) (-747, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell003 :
    qlt (-747, 640) (-93, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-747, 640) (-93, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell004 :
    qlt (-93, 80) (-741, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-93, 80) (-741, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell005 :
    qlt (-741, 640) (-369, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-741, 640) (-369, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell006 :
    qlt (-369, 320) (-147, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-369, 320) (-147, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell007 :
    qlt (-147, 128) (-183, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-147, 128) (-183, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell008 :
    qlt (-183, 160) (-729, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-183, 160) (-729, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell009 :
    qlt (-729, 640) (-363, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-729, 640) (-363, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell010 :
    qlt (-363, 320) (-723, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-363, 320) (-723, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_051_cell011 :
    qlt (-723, 640) (-9, 8) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-723, 640) (-9, 8)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-189, 160), (-753, 640), (-75, 64), (-747, 640),
  (-93, 80), (-741, 640), (-369, 320), (-147, 128),
  (-183, 160), (-729, 640), (-363, 320), (-723, 640),
  (-9, 8)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_051_cell000.1, root088_m3_q3F_zneg_051_cell000.2, root088_m3_q3F_zneg_051_cell001.1, root088_m3_q3F_zneg_051_cell001.2, root088_m3_q3F_zneg_051_cell002.1, root088_m3_q3F_zneg_051_cell002.2, root088_m3_q3F_zneg_051_cell003.1, root088_m3_q3F_zneg_051_cell003.2, root088_m3_q3F_zneg_051_cell004.1, root088_m3_q3F_zneg_051_cell004.2, root088_m3_q3F_zneg_051_cell005.1, root088_m3_q3F_zneg_051_cell005.2, root088_m3_q3F_zneg_051_cell006.1, root088_m3_q3F_zneg_051_cell006.2, root088_m3_q3F_zneg_051_cell007.1, root088_m3_q3F_zneg_051_cell007.2, root088_m3_q3F_zneg_051_cell008.1, root088_m3_q3F_zneg_051_cell008.2, root088_m3_q3F_zneg_051_cell009.1, root088_m3_q3F_zneg_051_cell009.2, root088_m3_q3F_zneg_051_cell010.1, root088_m3_q3F_zneg_051_cell010.2, root088_m3_q3F_zneg_051_cell011.1, root088_m3_q3F_zneg_051_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg07R002

end
