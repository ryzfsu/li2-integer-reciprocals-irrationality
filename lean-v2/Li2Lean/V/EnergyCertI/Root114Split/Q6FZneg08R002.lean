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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R002

open IK

private theorem root088_m3_q6F_zneg_050_cell000 :
    qlt (-8151, 2560) (-3255, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8151, 2560) (-3255, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell001 :
    qlt (-3255, 1024) (-2031, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3255, 1024) (-2031, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell002 :
    qlt (-2031, 640) (-16221, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2031, 640) (-16221, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell003 :
    qlt (-16221, 5120) (-8097, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16221, 5120) (-8097, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell004 :
    qlt (-8097, 2560) (-16167, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8097, 2560) (-16167, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell005 :
    qlt (-16167, 5120) (-807, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16167, 5120) (-807, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell006 :
    qlt (-807, 256) (-16113, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-807, 256) (-16113, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell007 :
    qlt (-16113, 5120) (-8043, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16113, 5120) (-8043, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell008 :
    qlt (-8043, 2560) (-16059, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8043, 2560) (-16059, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell009 :
    qlt (-16059, 5120) (-501, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-16059, 5120) (-501, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell010 :
    qlt (-501, 160) (-3201, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-501, 160) (-3201, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell011 :
    qlt (-3201, 1024) (-7989, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3201, 1024) (-7989, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_050_cell012 :
    qlt (-7989, 2560) (-15951, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7989, 2560) (-15951, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-8151, 2560), (-3255, 1024), (-2031, 640), (-16221, 5120),
  (-8097, 2560), (-16167, 5120), (-807, 256), (-16113, 5120),
  (-8043, 2560), (-16059, 5120), (-501, 160), (-3201, 1024),
  (-7989, 2560), (-15951, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_050_cell000.1, root088_m3_q6F_zneg_050_cell000.2, root088_m3_q6F_zneg_050_cell001.1, root088_m3_q6F_zneg_050_cell001.2, root088_m3_q6F_zneg_050_cell002.1, root088_m3_q6F_zneg_050_cell002.2, root088_m3_q6F_zneg_050_cell003.1, root088_m3_q6F_zneg_050_cell003.2, root088_m3_q6F_zneg_050_cell004.1, root088_m3_q6F_zneg_050_cell004.2, root088_m3_q6F_zneg_050_cell005.1, root088_m3_q6F_zneg_050_cell005.2, root088_m3_q6F_zneg_050_cell006.1, root088_m3_q6F_zneg_050_cell006.2, root088_m3_q6F_zneg_050_cell007.1, root088_m3_q6F_zneg_050_cell007.2, root088_m3_q6F_zneg_050_cell008.1, root088_m3_q6F_zneg_050_cell008.2, root088_m3_q6F_zneg_050_cell009.1, root088_m3_q6F_zneg_050_cell009.2, root088_m3_q6F_zneg_050_cell010.1, root088_m3_q6F_zneg_050_cell010.2, root088_m3_q6F_zneg_050_cell011.1, root088_m3_q6F_zneg_050_cell011.2, root088_m3_q6F_zneg_050_cell012.1, root088_m3_q6F_zneg_050_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R002

end
