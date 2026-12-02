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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R006

open IK

private theorem root088_m3_q3F_zneg_041_cell000 :
    qlt (-279, 160) (-1113, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-279, 160) (-1113, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell001 :
    qlt (-1113, 640) (-111, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1113, 640) (-111, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell002 :
    qlt (-111, 64) (-1107, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-111, 64) (-1107, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell003 :
    qlt (-1107, 640) (-69, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1107, 640) (-69, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell004 :
    qlt (-69, 40) (-1101, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-69, 40) (-1101, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell005 :
    qlt (-1101, 640) (-549, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1101, 640) (-549, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell006 :
    qlt (-549, 320) (-219, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-549, 320) (-219, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell007 :
    qlt (-219, 128) (-273, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-219, 128) (-273, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell008 :
    qlt (-273, 160) (-1089, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-273, 160) (-1089, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell009 :
    qlt (-1089, 640) (-543, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1089, 640) (-543, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell010 :
    qlt (-543, 320) (-1083, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-543, 320) (-1083, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_041_cell011 :
    qlt (-1083, 640) (-27, 16) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1083, 640) (-27, 16)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-279, 160), (-1113, 640), (-111, 64), (-1107, 640),
  (-69, 40), (-1101, 640), (-549, 320), (-219, 128),
  (-273, 160), (-1089, 640), (-543, 320), (-1083, 640),
  (-27, 16)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_041_cell000.1, root088_m3_q3F_zneg_041_cell000.2, root088_m3_q3F_zneg_041_cell001.1, root088_m3_q3F_zneg_041_cell001.2, root088_m3_q3F_zneg_041_cell002.1, root088_m3_q3F_zneg_041_cell002.2, root088_m3_q3F_zneg_041_cell003.1, root088_m3_q3F_zneg_041_cell003.2, root088_m3_q3F_zneg_041_cell004.1, root088_m3_q3F_zneg_041_cell004.2, root088_m3_q3F_zneg_041_cell005.1, root088_m3_q3F_zneg_041_cell005.2, root088_m3_q3F_zneg_041_cell006.1, root088_m3_q3F_zneg_041_cell006.2, root088_m3_q3F_zneg_041_cell007.1, root088_m3_q3F_zneg_041_cell007.2, root088_m3_q3F_zneg_041_cell008.1, root088_m3_q3F_zneg_041_cell008.2, root088_m3_q3F_zneg_041_cell009.1, root088_m3_q3F_zneg_041_cell009.2, root088_m3_q3F_zneg_041_cell010.1, root088_m3_q3F_zneg_041_cell010.2, root088_m3_q3F_zneg_041_cell011.1, root088_m3_q3F_zneg_041_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg05R006

end
