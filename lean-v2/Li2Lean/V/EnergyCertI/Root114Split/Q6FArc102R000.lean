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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R000

open IK

private theorem root088_m3_q6F_arc1_014_cell000 :
    qlt (99, 128) (199, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (99, 128) (199, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_014_cell001 :
    qlt (199, 256) (25, 32) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (199, 256) (25, 32)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_014_cell002 :
    qlt (25, 32) (201, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (25, 32) (201, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_014_cell003 :
    qlt (201, 256) (101, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (201, 256) (101, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_014_cell004 :
    qlt (101, 128) (51, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (101, 128) (51, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_014_cell005 :
    qlt (51, 64) (205, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (51, 64) (205, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) [
  (99, 128), (199, 256), (25, 32), (201, 256),
  (101, 128), (51, 64), (205, 256)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc1_014_cell000.1, root088_m3_q6F_arc1_014_cell000.2, root088_m3_q6F_arc1_014_cell001.1, root088_m3_q6F_arc1_014_cell001.2, root088_m3_q6F_arc1_014_cell002.1, root088_m3_q6F_arc1_014_cell002.2, root088_m3_q6F_arc1_014_cell003.1, root088_m3_q6F_arc1_014_cell003.2, root088_m3_q6F_arc1_014_cell004.1, root088_m3_q6F_arc1_014_cell004.2, root088_m3_q6F_arc1_014_cell005.1, root088_m3_q6F_arc1_014_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc102R000

end
