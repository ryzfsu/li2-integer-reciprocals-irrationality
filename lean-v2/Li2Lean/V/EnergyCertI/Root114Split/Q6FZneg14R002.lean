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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R002

open IK

private theorem root088_m3_q6F_zneg_086_cell000 :
    qlt (-1833, 2560) (-3639, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1833, 2560) (-3639, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell001 :
    qlt (-3639, 5120) (-903, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3639, 5120) (-903, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell002 :
    qlt (-903, 1280) (-717, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-903, 1280) (-717, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell003 :
    qlt (-717, 1024) (-1779, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-717, 1024) (-1779, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell004 :
    qlt (-1779, 2560) (-3531, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1779, 2560) (-3531, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell005 :
    qlt (-3531, 5120) (-219, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3531, 5120) (-219, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell006 :
    qlt (-219, 320) (-3477, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-219, 320) (-3477, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell007 :
    qlt (-3477, 5120) (-345, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3477, 5120) (-345, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell008 :
    qlt (-345, 512) (-3423, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-345, 512) (-3423, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell009 :
    qlt (-3423, 5120) (-849, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3423, 5120) (-849, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell010 :
    qlt (-849, 1280) (-3369, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-849, 1280) (-3369, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell011 :
    qlt (-3369, 5120) (-1671, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3369, 5120) (-1671, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_086_cell012 :
    qlt (-1671, 2560) (-663, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1671, 2560) (-663, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-1833, 2560), (-3639, 5120), (-903, 1280), (-717, 1024),
  (-1779, 2560), (-3531, 5120), (-219, 320), (-3477, 5120),
  (-345, 512), (-3423, 5120), (-849, 1280), (-3369, 5120),
  (-1671, 2560), (-663, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_086_cell000.1, root088_m3_q6F_zneg_086_cell000.2, root088_m3_q6F_zneg_086_cell001.1, root088_m3_q6F_zneg_086_cell001.2, root088_m3_q6F_zneg_086_cell002.1, root088_m3_q6F_zneg_086_cell002.2, root088_m3_q6F_zneg_086_cell003.1, root088_m3_q6F_zneg_086_cell003.2, root088_m3_q6F_zneg_086_cell004.1, root088_m3_q6F_zneg_086_cell004.2, root088_m3_q6F_zneg_086_cell005.1, root088_m3_q6F_zneg_086_cell005.2, root088_m3_q6F_zneg_086_cell006.1, root088_m3_q6F_zneg_086_cell006.2, root088_m3_q6F_zneg_086_cell007.1, root088_m3_q6F_zneg_086_cell007.2, root088_m3_q6F_zneg_086_cell008.1, root088_m3_q6F_zneg_086_cell008.2, root088_m3_q6F_zneg_086_cell009.1, root088_m3_q6F_zneg_086_cell009.2, root088_m3_q6F_zneg_086_cell010.1, root088_m3_q6F_zneg_086_cell010.2, root088_m3_q6F_zneg_086_cell011.1, root088_m3_q6F_zneg_086_cell011.2, root088_m3_q6F_zneg_086_cell012.1, root088_m3_q6F_zneg_086_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R002

end
