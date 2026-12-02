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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc200R005

open IK

private theorem root088_m3_q6F_arc2_005_cell000 :
    qlt (15, 128) (31, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (15, 128) (31, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_005_cell001 :
    qlt (31, 256) (1, 8) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (31, 256) (1, 8)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_005_cell002 :
    qlt (1, 8) (33, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (1, 8) (33, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_005_cell003 :
    qlt (33, 256) (17, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (33, 256) (17, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_005_cell004 :
    qlt (17, 128) (35, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (17, 128) (35, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_005_cell005 :
    qlt (35, 256) (9, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (35, 256) (9, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) [
  (15, 128), (31, 256), (1, 8), (33, 256),
  (17, 128), (35, 256), (9, 64)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc2_005_cell000.1, root088_m3_q6F_arc2_005_cell000.2, root088_m3_q6F_arc2_005_cell001.1, root088_m3_q6F_arc2_005_cell001.2, root088_m3_q6F_arc2_005_cell002.1, root088_m3_q6F_arc2_005_cell002.2, root088_m3_q6F_arc2_005_cell003.1, root088_m3_q6F_arc2_005_cell003.2, root088_m3_q6F_arc2_005_cell004.1, root088_m3_q6F_arc2_005_cell004.2, root088_m3_q6F_arc2_005_cell005.1, root088_m3_q6F_arc2_005_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc200R005

end
