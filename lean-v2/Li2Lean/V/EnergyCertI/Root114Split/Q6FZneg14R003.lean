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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R003

open IK

private theorem root088_m3_q6F_zneg_087_cell000 :
    qlt (-663, 1024) (-411, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-663, 1024) (-411, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell001 :
    qlt (-411, 640) (-3261, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-411, 640) (-3261, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell002 :
    qlt (-3261, 5120) (-1617, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3261, 5120) (-1617, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell003 :
    qlt (-1617, 2560) (-3207, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1617, 2560) (-3207, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell004 :
    qlt (-3207, 5120) (-159, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3207, 5120) (-159, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell005 :
    qlt (-159, 256) (-3153, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-159, 256) (-3153, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell006 :
    qlt (-3153, 5120) (-1563, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3153, 5120) (-1563, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell007 :
    qlt (-1563, 2560) (-3099, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1563, 2560) (-3099, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_087_cell008 :
    qlt (-3099, 5120) (-3, 5) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3099, 5120) (-3, 5)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-663, 1024), (-411, 640), (-3261, 5120), (-1617, 2560),
  (-3207, 5120), (-159, 256), (-3153, 5120), (-1563, 2560),
  (-3099, 5120), (-3, 5)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_087_cell000.1, root088_m3_q6F_zneg_087_cell000.2, root088_m3_q6F_zneg_087_cell001.1, root088_m3_q6F_zneg_087_cell001.2, root088_m3_q6F_zneg_087_cell002.1, root088_m3_q6F_zneg_087_cell002.2, root088_m3_q6F_zneg_087_cell003.1, root088_m3_q6F_zneg_087_cell003.2, root088_m3_q6F_zneg_087_cell004.1, root088_m3_q6F_zneg_087_cell004.2, root088_m3_q6F_zneg_087_cell005.1, root088_m3_q6F_zneg_087_cell005.2, root088_m3_q6F_zneg_087_cell006.1, root088_m3_q6F_zneg_087_cell006.2, root088_m3_q6F_zneg_087_cell007.1, root088_m3_q6F_zneg_087_cell007.2, root088_m3_q6F_zneg_087_cell008.1, root088_m3_q6F_zneg_087_cell008.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R003

end
