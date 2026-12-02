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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R000

open IK

private theorem root088_m3_q6F_zneg_006_cell000 :
    qlt (-1509, 256) (-60333, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1509, 256) (-60333, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell001 :
    qlt (-60333, 10240) (-30153, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60333, 10240) (-30153, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell002 :
    qlt (-30153, 5120) (-60279, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30153, 5120) (-60279, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell003 :
    qlt (-60279, 10240) (-15063, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60279, 10240) (-15063, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell004 :
    qlt (-15063, 2560) (-12045, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15063, 2560) (-12045, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell005 :
    qlt (-12045, 2048) (-30099, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12045, 2048) (-30099, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell006 :
    qlt (-30099, 5120) (-60171, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30099, 5120) (-60171, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell007 :
    qlt (-60171, 10240) (-3759, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60171, 10240) (-3759, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell008 :
    qlt (-3759, 640) (-60117, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3759, 640) (-60117, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell009 :
    qlt (-60117, 10240) (-6009, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60117, 10240) (-6009, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell010 :
    qlt (-6009, 1024) (-60063, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6009, 1024) (-60063, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell011 :
    qlt (-60063, 10240) (-15009, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60063, 10240) (-15009, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_006_cell012 :
    qlt (-15009, 2560) (-60009, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15009, 2560) (-60009, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-1509, 256), (-60333, 10240), (-30153, 5120), (-60279, 10240),
  (-15063, 2560), (-12045, 2048), (-30099, 5120), (-60171, 10240),
  (-3759, 640), (-60117, 10240), (-6009, 1024), (-60063, 10240),
  (-15009, 2560), (-60009, 10240)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_006_cell000.1, root088_m3_q6F_zneg_006_cell000.2, root088_m3_q6F_zneg_006_cell001.1, root088_m3_q6F_zneg_006_cell001.2, root088_m3_q6F_zneg_006_cell002.1, root088_m3_q6F_zneg_006_cell002.2, root088_m3_q6F_zneg_006_cell003.1, root088_m3_q6F_zneg_006_cell003.2, root088_m3_q6F_zneg_006_cell004.1, root088_m3_q6F_zneg_006_cell004.2, root088_m3_q6F_zneg_006_cell005.1, root088_m3_q6F_zneg_006_cell005.2, root088_m3_q6F_zneg_006_cell006.1, root088_m3_q6F_zneg_006_cell006.2, root088_m3_q6F_zneg_006_cell007.1, root088_m3_q6F_zneg_006_cell007.2, root088_m3_q6F_zneg_006_cell008.1, root088_m3_q6F_zneg_006_cell008.2, root088_m3_q6F_zneg_006_cell009.1, root088_m3_q6F_zneg_006_cell009.2, root088_m3_q6F_zneg_006_cell010.1, root088_m3_q6F_zneg_006_cell010.2, root088_m3_q6F_zneg_006_cell011.1, root088_m3_q6F_zneg_006_cell011.2, root088_m3_q6F_zneg_006_cell012.1, root088_m3_q6F_zneg_006_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R000

end
