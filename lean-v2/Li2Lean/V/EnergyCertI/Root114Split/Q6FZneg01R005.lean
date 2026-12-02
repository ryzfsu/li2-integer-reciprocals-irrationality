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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R005

open IK

private theorem root088_m3_q6F_zneg_011_cell000 :
    qlt (-11721, 2048) (-29289, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11721, 2048) (-29289, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell001 :
    qlt (-29289, 5120) (-58551, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29289, 5120) (-58551, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell002 :
    qlt (-58551, 10240) (-14631, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58551, 10240) (-14631, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell003 :
    qlt (-14631, 2560) (-58497, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14631, 2560) (-58497, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell004 :
    qlt (-58497, 10240) (-5847, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58497, 10240) (-5847, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell005 :
    qlt (-5847, 1024) (-58443, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5847, 1024) (-58443, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell006 :
    qlt (-58443, 10240) (-3651, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58443, 10240) (-3651, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell007 :
    qlt (-3651, 640) (-58389, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3651, 640) (-58389, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell008 :
    qlt (-58389, 10240) (-29181, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58389, 10240) (-29181, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell009 :
    qlt (-29181, 5120) (-11667, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29181, 5120) (-11667, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell010 :
    qlt (-11667, 2048) (-14577, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11667, 2048) (-14577, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell011 :
    qlt (-14577, 2560) (-58281, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14577, 2560) (-58281, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_011_cell012 :
    qlt (-58281, 10240) (-29127, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58281, 10240) (-29127, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-11721, 2048), (-29289, 5120), (-58551, 10240), (-14631, 2560),
  (-58497, 10240), (-5847, 1024), (-58443, 10240), (-3651, 640),
  (-58389, 10240), (-29181, 5120), (-11667, 2048), (-14577, 2560),
  (-58281, 10240), (-29127, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_011_cell000.1, root088_m3_q6F_zneg_011_cell000.2, root088_m3_q6F_zneg_011_cell001.1, root088_m3_q6F_zneg_011_cell001.2, root088_m3_q6F_zneg_011_cell002.1, root088_m3_q6F_zneg_011_cell002.2, root088_m3_q6F_zneg_011_cell003.1, root088_m3_q6F_zneg_011_cell003.2, root088_m3_q6F_zneg_011_cell004.1, root088_m3_q6F_zneg_011_cell004.2, root088_m3_q6F_zneg_011_cell005.1, root088_m3_q6F_zneg_011_cell005.2, root088_m3_q6F_zneg_011_cell006.1, root088_m3_q6F_zneg_011_cell006.2, root088_m3_q6F_zneg_011_cell007.1, root088_m3_q6F_zneg_011_cell007.2, root088_m3_q6F_zneg_011_cell008.1, root088_m3_q6F_zneg_011_cell008.2, root088_m3_q6F_zneg_011_cell009.1, root088_m3_q6F_zneg_011_cell009.2, root088_m3_q6F_zneg_011_cell010.1, root088_m3_q6F_zneg_011_cell010.2, root088_m3_q6F_zneg_011_cell011.1, root088_m3_q6F_zneg_011_cell011.2, root088_m3_q6F_zneg_011_cell012.1, root088_m3_q6F_zneg_011_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R005

end
