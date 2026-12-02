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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R001

open IK

private theorem root088_m3_q6F_zneg_043_cell000 :
    qlt (-18759, 5120) (-4683, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18759, 5120) (-4683, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell001 :
    qlt (-4683, 1280) (-3741, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4683, 1280) (-3741, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell002 :
    qlt (-3741, 1024) (-9339, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3741, 1024) (-9339, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell003 :
    qlt (-9339, 2560) (-18651, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9339, 2560) (-18651, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell004 :
    qlt (-18651, 5120) (-291, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18651, 5120) (-291, 80)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell005 :
    qlt (-291, 80) (-18597, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-291, 80) (-18597, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell006 :
    qlt (-18597, 5120) (-1857, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18597, 5120) (-1857, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell007 :
    qlt (-1857, 512) (-18543, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1857, 512) (-18543, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell008 :
    qlt (-18543, 5120) (-4629, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18543, 5120) (-4629, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell009 :
    qlt (-4629, 1280) (-18489, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4629, 1280) (-18489, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell010 :
    qlt (-18489, 5120) (-9231, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18489, 5120) (-9231, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell011 :
    qlt (-9231, 2560) (-3687, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9231, 2560) (-3687, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_043_cell012 :
    qlt (-3687, 1024) (-2301, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3687, 1024) (-2301, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-18759, 5120), (-4683, 1280), (-3741, 1024), (-9339, 2560),
  (-18651, 5120), (-291, 80), (-18597, 5120), (-1857, 512),
  (-18543, 5120), (-4629, 1280), (-18489, 5120), (-9231, 2560),
  (-3687, 1024), (-2301, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_043_cell000.1, root088_m3_q6F_zneg_043_cell000.2, root088_m3_q6F_zneg_043_cell001.1, root088_m3_q6F_zneg_043_cell001.2, root088_m3_q6F_zneg_043_cell002.1, root088_m3_q6F_zneg_043_cell002.2, root088_m3_q6F_zneg_043_cell003.1, root088_m3_q6F_zneg_043_cell003.2, root088_m3_q6F_zneg_043_cell004.1, root088_m3_q6F_zneg_043_cell004.2, root088_m3_q6F_zneg_043_cell005.1, root088_m3_q6F_zneg_043_cell005.2, root088_m3_q6F_zneg_043_cell006.1, root088_m3_q6F_zneg_043_cell006.2, root088_m3_q6F_zneg_043_cell007.1, root088_m3_q6F_zneg_043_cell007.2, root088_m3_q6F_zneg_043_cell008.1, root088_m3_q6F_zneg_043_cell008.2, root088_m3_q6F_zneg_043_cell009.1, root088_m3_q6F_zneg_043_cell009.2, root088_m3_q6F_zneg_043_cell010.1, root088_m3_q6F_zneg_043_cell010.2, root088_m3_q6F_zneg_043_cell011.1, root088_m3_q6F_zneg_043_cell011.2, root088_m3_q6F_zneg_043_cell012.1, root088_m3_q6F_zneg_043_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R001

end
