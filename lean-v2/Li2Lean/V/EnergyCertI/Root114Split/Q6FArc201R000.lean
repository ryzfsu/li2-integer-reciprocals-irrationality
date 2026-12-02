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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc201R000

open IK

private theorem root088_m3_q6F_arc2_007_cell000 :
    qlt (21, 128) (43, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (21, 128) (43, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_007_cell001 :
    qlt (43, 256) (11, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (43, 256) (11, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_007_cell002 :
    qlt (11, 64) (45, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (11, 64) (45, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_007_cell003 :
    qlt (45, 256) (23, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (45, 256) (23, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_007_cell004 :
    qlt (23, 128) (47, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (23, 128) (47, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc2_007_cell005 :
    qlt (47, 256) (3, 16) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc2) (47, 256) (3, 16)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc2) (kzQ 6) [
  (21, 128), (43, 256), (11, 64), (45, 256),
  (23, 128), (47, 256), (3, 16)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc2_007_cell000.1, root088_m3_q6F_arc2_007_cell000.2, root088_m3_q6F_arc2_007_cell001.1, root088_m3_q6F_arc2_007_cell001.2, root088_m3_q6F_arc2_007_cell002.1, root088_m3_q6F_arc2_007_cell002.2, root088_m3_q6F_arc2_007_cell003.1, root088_m3_q6F_arc2_007_cell003.2, root088_m3_q6F_arc2_007_cell004.1, root088_m3_q6F_arc2_007_cell004.2, root088_m3_q6F_arc2_007_cell005.1, root088_m3_q6F_arc2_007_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc201R000

end
