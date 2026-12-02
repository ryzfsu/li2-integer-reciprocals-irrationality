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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R002

open IK

private theorem root088_m3_q3F_zneg_023_cell000 :
    qlt (-3207, 1280) (-801, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3207, 1280) (-801, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell001 :
    qlt (-801, 320) (-3201, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-801, 320) (-3201, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell002 :
    qlt (-3201, 1280) (-1599, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3201, 1280) (-1599, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell003 :
    qlt (-1599, 640) (-639, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1599, 640) (-639, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell004 :
    qlt (-639, 256) (-399, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-639, 256) (-399, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell005 :
    qlt (-399, 160) (-3189, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-399, 160) (-3189, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell006 :
    qlt (-3189, 1280) (-1593, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3189, 1280) (-1593, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell007 :
    qlt (-1593, 640) (-3183, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1593, 640) (-3183, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell008 :
    qlt (-3183, 1280) (-159, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3183, 1280) (-159, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell009 :
    qlt (-159, 64) (-3177, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-159, 64) (-3177, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell010 :
    qlt (-3177, 1280) (-1587, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3177, 1280) (-1587, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_023_cell011 :
    qlt (-1587, 640) (-3171, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1587, 640) (-3171, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3207, 1280), (-801, 320), (-3201, 1280), (-1599, 640),
  (-639, 256), (-399, 160), (-3189, 1280), (-1593, 640),
  (-3183, 1280), (-159, 64), (-3177, 1280), (-1587, 640),
  (-3171, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_023_cell000.1, root088_m3_q3F_zneg_023_cell000.2, root088_m3_q3F_zneg_023_cell001.1, root088_m3_q3F_zneg_023_cell001.2, root088_m3_q3F_zneg_023_cell002.1, root088_m3_q3F_zneg_023_cell002.2, root088_m3_q3F_zneg_023_cell003.1, root088_m3_q3F_zneg_023_cell003.2, root088_m3_q3F_zneg_023_cell004.1, root088_m3_q3F_zneg_023_cell004.2, root088_m3_q3F_zneg_023_cell005.1, root088_m3_q3F_zneg_023_cell005.2, root088_m3_q3F_zneg_023_cell006.1, root088_m3_q3F_zneg_023_cell006.2, root088_m3_q3F_zneg_023_cell007.1, root088_m3_q3F_zneg_023_cell007.2, root088_m3_q3F_zneg_023_cell008.1, root088_m3_q3F_zneg_023_cell008.2, root088_m3_q3F_zneg_023_cell009.1, root088_m3_q3F_zneg_023_cell009.2, root088_m3_q3F_zneg_023_cell010.1, root088_m3_q3F_zneg_023_cell010.2, root088_m3_q3F_zneg_023_cell011.1, root088_m3_q3F_zneg_023_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R002

end
