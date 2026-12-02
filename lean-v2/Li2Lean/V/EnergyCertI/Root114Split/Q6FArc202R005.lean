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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc202R005

open IK

private theorem root088_m3_q6F_arc2_019_cell000 :
    qlt (57, 128) (115, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (57, 128) (115, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_019_cell001 :
    qlt (115, 256) (29, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (115, 256) (29, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_019_cell002 :
    qlt (29, 64) (117, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (29, 64) (117, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_019_cell003 :
    qlt (117, 256) (59, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (117, 256) (59, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_019_cell004 :
    qlt (59, 128) (119, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (59, 128) (119, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_019_cell005 :
    qlt (119, 256) (15, 32) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (119, 256) (15, 32)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) [
  (57, 128), (115, 256), (29, 64), (117, 256),
  (59, 128), (119, 256), (15, 32)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc2_019_cell000.1, root088_m3_q6F_arc2_019_cell000.2, root088_m3_q6F_arc2_019_cell001.1, root088_m3_q6F_arc2_019_cell001.2, root088_m3_q6F_arc2_019_cell002.1, root088_m3_q6F_arc2_019_cell002.2, root088_m3_q6F_arc2_019_cell003.1, root088_m3_q6F_arc2_019_cell003.2, root088_m3_q6F_arc2_019_cell004.1, root088_m3_q6F_arc2_019_cell004.2, root088_m3_q6F_arc2_019_cell005.1, root088_m3_q6F_arc2_019_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc202R005

end
