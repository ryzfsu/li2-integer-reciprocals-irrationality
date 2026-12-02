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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R002

open IK

private theorem root088_m3_q6F_zneg_008_cell000 :
    qlt (-29829, 5120) (-59631, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29829, 5120) (-59631, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell001 :
    qlt (-59631, 10240) (-14901, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59631, 10240) (-14901, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell002 :
    qlt (-14901, 2560) (-59577, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14901, 2560) (-59577, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell003 :
    qlt (-59577, 10240) (-5955, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59577, 10240) (-5955, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell004 :
    qlt (-5955, 1024) (-59523, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5955, 1024) (-59523, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell005 :
    qlt (-59523, 10240) (-7437, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59523, 10240) (-7437, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell006 :
    qlt (-7437, 1280) (-59469, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7437, 1280) (-59469, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell007 :
    qlt (-59469, 10240) (-29721, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59469, 10240) (-29721, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell008 :
    qlt (-29721, 5120) (-11883, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29721, 5120) (-11883, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell009 :
    qlt (-11883, 2048) (-14847, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11883, 2048) (-14847, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell010 :
    qlt (-14847, 2560) (-59361, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14847, 2560) (-59361, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell011 :
    qlt (-59361, 10240) (-29667, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59361, 10240) (-29667, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_008_cell012 :
    qlt (-29667, 5120) (-59307, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29667, 5120) (-59307, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-29829, 5120), (-59631, 10240), (-14901, 2560), (-59577, 10240),
  (-5955, 1024), (-59523, 10240), (-7437, 1280), (-59469, 10240),
  (-29721, 5120), (-11883, 2048), (-14847, 2560), (-59361, 10240),
  (-29667, 5120), (-59307, 10240)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_008_cell000.1, root088_m3_q6F_zneg_008_cell000.2, root088_m3_q6F_zneg_008_cell001.1, root088_m3_q6F_zneg_008_cell001.2, root088_m3_q6F_zneg_008_cell002.1, root088_m3_q6F_zneg_008_cell002.2, root088_m3_q6F_zneg_008_cell003.1, root088_m3_q6F_zneg_008_cell003.2, root088_m3_q6F_zneg_008_cell004.1, root088_m3_q6F_zneg_008_cell004.2, root088_m3_q6F_zneg_008_cell005.1, root088_m3_q6F_zneg_008_cell005.2, root088_m3_q6F_zneg_008_cell006.1, root088_m3_q6F_zneg_008_cell006.2, root088_m3_q6F_zneg_008_cell007.1, root088_m3_q6F_zneg_008_cell007.2, root088_m3_q6F_zneg_008_cell008.1, root088_m3_q6F_zneg_008_cell008.2, root088_m3_q6F_zneg_008_cell009.1, root088_m3_q6F_zneg_008_cell009.2, root088_m3_q6F_zneg_008_cell010.1, root088_m3_q6F_zneg_008_cell010.2, root088_m3_q6F_zneg_008_cell011.1, root088_m3_q6F_zneg_008_cell011.2, root088_m3_q6F_zneg_008_cell012.1, root088_m3_q6F_zneg_008_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R002

end
