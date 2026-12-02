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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R003

open IK

private theorem root088_m3_q6F_arc2_031_cell000 :
    qlt (93, 128) (187, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (93, 128) (187, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_031_cell001 :
    qlt (187, 256) (47, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (187, 256) (47, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_031_cell002 :
    qlt (47, 64) (189, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (47, 64) (189, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_031_cell003 :
    qlt (189, 256) (95, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (189, 256) (95, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_031_cell004 :
    qlt (95, 128) (191, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (95, 128) (191, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_031_cell005 :
    qlt (191, 256) (3, 4) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (191, 256) (3, 4)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) [
  (93, 128), (187, 256), (47, 64), (189, 256),
  (95, 128), (191, 256), (3, 4)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc2_031_cell000.1, root088_m3_q6F_arc2_031_cell000.2, root088_m3_q6F_arc2_031_cell001.1, root088_m3_q6F_arc2_031_cell001.2, root088_m3_q6F_arc2_031_cell002.1, root088_m3_q6F_arc2_031_cell002.2, root088_m3_q6F_arc2_031_cell003.1, root088_m3_q6F_arc2_031_cell003.2, root088_m3_q6F_arc2_031_cell004.1, root088_m3_q6F_arc2_031_cell004.2, root088_m3_q6F_arc2_031_cell005.1, root088_m3_q6F_arc2_031_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc204R003

end
