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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R000

open IK

private theorem root088_m3_q3F_zneg_021_cell000 :
    qlt (-3279, 1280) (-819, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3279, 1280) (-819, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell001 :
    qlt (-819, 320) (-3273, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-819, 320) (-3273, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell002 :
    qlt (-3273, 1280) (-327, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3273, 1280) (-327, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell003 :
    qlt (-327, 128) (-3267, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-327, 128) (-3267, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell004 :
    qlt (-3267, 1280) (-51, 20) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3267, 1280) (-51, 20)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell005 :
    qlt (-51, 20) (-3261, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-51, 20) (-3261, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell006 :
    qlt (-3261, 1280) (-1629, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3261, 1280) (-1629, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell007 :
    qlt (-1629, 640) (-651, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1629, 640) (-651, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell008 :
    qlt (-651, 256) (-813, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-651, 256) (-813, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell009 :
    qlt (-813, 320) (-3249, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-813, 320) (-3249, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell010 :
    qlt (-3249, 1280) (-1623, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3249, 1280) (-1623, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_021_cell011 :
    qlt (-1623, 640) (-3243, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1623, 640) (-3243, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3279, 1280), (-819, 320), (-3273, 1280), (-327, 128),
  (-3267, 1280), (-51, 20), (-3261, 1280), (-1629, 640),
  (-651, 256), (-813, 320), (-3249, 1280), (-1623, 640),
  (-3243, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_021_cell000.1, root088_m3_q3F_zneg_021_cell000.2, root088_m3_q3F_zneg_021_cell001.1, root088_m3_q3F_zneg_021_cell001.2, root088_m3_q3F_zneg_021_cell002.1, root088_m3_q3F_zneg_021_cell002.2, root088_m3_q3F_zneg_021_cell003.1, root088_m3_q3F_zneg_021_cell003.2, root088_m3_q3F_zneg_021_cell004.1, root088_m3_q3F_zneg_021_cell004.2, root088_m3_q3F_zneg_021_cell005.1, root088_m3_q3F_zneg_021_cell005.2, root088_m3_q3F_zneg_021_cell006.1, root088_m3_q3F_zneg_021_cell006.2, root088_m3_q3F_zneg_021_cell007.1, root088_m3_q3F_zneg_021_cell007.2, root088_m3_q3F_zneg_021_cell008.1, root088_m3_q3F_zneg_021_cell008.2, root088_m3_q3F_zneg_021_cell009.1, root088_m3_q3F_zneg_021_cell009.2, root088_m3_q3F_zneg_021_cell010.1, root088_m3_q3F_zneg_021_cell010.2, root088_m3_q3F_zneg_021_cell011.1, root088_m3_q3F_zneg_021_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg03R000

end
