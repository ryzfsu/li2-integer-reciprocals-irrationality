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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R001

open IK

private theorem root088_m3_q6F_zneg_055_cell000 :
    qlt (-14547, 5120) (-363, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14547, 5120) (-363, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell001 :
    qlt (-363, 128) (-14493, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-363, 128) (-14493, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell002 :
    qlt (-14493, 5120) (-7233, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14493, 5120) (-7233, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell003 :
    qlt (-7233, 2560) (-14439, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7233, 2560) (-14439, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell004 :
    qlt (-14439, 5120) (-3603, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14439, 5120) (-3603, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell005 :
    qlt (-3603, 1280) (-2877, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3603, 1280) (-2877, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell006 :
    qlt (-2877, 1024) (-7179, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2877, 1024) (-7179, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell007 :
    qlt (-7179, 2560) (-14331, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7179, 2560) (-14331, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell008 :
    qlt (-14331, 5120) (-447, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14331, 5120) (-447, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell009 :
    qlt (-447, 160) (-14277, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-447, 160) (-14277, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell010 :
    qlt (-14277, 5120) (-1425, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14277, 5120) (-1425, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell011 :
    qlt (-1425, 512) (-14223, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1425, 512) (-14223, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_055_cell012 :
    qlt (-14223, 5120) (-3549, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14223, 5120) (-3549, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-14547, 5120), (-363, 128), (-14493, 5120), (-7233, 2560),
  (-14439, 5120), (-3603, 1280), (-2877, 1024), (-7179, 2560),
  (-14331, 5120), (-447, 160), (-14277, 5120), (-1425, 512),
  (-14223, 5120), (-3549, 1280)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_055_cell000.1, root088_m3_q6F_zneg_055_cell000.2, root088_m3_q6F_zneg_055_cell001.1, root088_m3_q6F_zneg_055_cell001.2, root088_m3_q6F_zneg_055_cell002.1, root088_m3_q6F_zneg_055_cell002.2, root088_m3_q6F_zneg_055_cell003.1, root088_m3_q6F_zneg_055_cell003.2, root088_m3_q6F_zneg_055_cell004.1, root088_m3_q6F_zneg_055_cell004.2, root088_m3_q6F_zneg_055_cell005.1, root088_m3_q6F_zneg_055_cell005.2, root088_m3_q6F_zneg_055_cell006.1, root088_m3_q6F_zneg_055_cell006.2, root088_m3_q6F_zneg_055_cell007.1, root088_m3_q6F_zneg_055_cell007.2, root088_m3_q6F_zneg_055_cell008.1, root088_m3_q6F_zneg_055_cell008.2, root088_m3_q6F_zneg_055_cell009.1, root088_m3_q6F_zneg_055_cell009.2, root088_m3_q6F_zneg_055_cell010.1, root088_m3_q6F_zneg_055_cell010.2, root088_m3_q6F_zneg_055_cell011.1, root088_m3_q6F_zneg_055_cell011.2, root088_m3_q6F_zneg_055_cell012.1, root088_m3_q6F_zneg_055_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R001

end
