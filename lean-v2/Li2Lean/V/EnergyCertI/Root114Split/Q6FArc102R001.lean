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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R001

open IK

private theorem root088_m3_q6F_arc1_015_cell000 :
    qlt (205, 256) (103, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (205, 256) (103, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_015_cell001 :
    qlt (103, 128) (207, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (103, 128) (207, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_015_cell002 :
    qlt (207, 256) (13, 16) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (207, 256) (13, 16)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_015_cell003 :
    qlt (13, 16) (209, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (13, 16) (209, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_015_cell004 :
    qlt (209, 256) (105, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (209, 256) (105, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_015_cell005 :
    qlt (105, 128) (53, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (105, 128) (53, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) [
  (205, 256), (103, 128), (207, 256), (13, 16),
  (209, 256), (105, 128), (53, 64)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc1_015_cell000.1, root088_m3_q6F_arc1_015_cell000.2, root088_m3_q6F_arc1_015_cell001.1, root088_m3_q6F_arc1_015_cell001.2, root088_m3_q6F_arc1_015_cell002.1, root088_m3_q6F_arc1_015_cell002.2, root088_m3_q6F_arc1_015_cell003.1, root088_m3_q6F_arc1_015_cell003.2, root088_m3_q6F_arc1_015_cell004.1, root088_m3_q6F_arc1_015_cell004.2, root088_m3_q6F_arc1_015_cell005.1, root088_m3_q6F_arc1_015_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R001

end
