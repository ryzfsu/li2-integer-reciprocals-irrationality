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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R004

open IK

private theorem root088_m3_q6F_arc1_011_cell000 :
    qlt (45, 64) (181, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (45, 64) (181, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_011_cell001 :
    qlt (181, 256) (91, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (181, 256) (91, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_011_cell002 :
    qlt (91, 128) (183, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (91, 128) (183, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_011_cell003 :
    qlt (183, 256) (23, 32) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (183, 256) (23, 32)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_011_cell004 :
    qlt (23, 32) (185, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (23, 32) (185, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_arc1_011_cell005 :
    qlt (185, 256) (93, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .arc1) (185, 256) (93, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .arc1) (kzQ 6) [
  (45, 64), (181, 256), (91, 128), (183, 256),
  (23, 32), (185, 256), (93, 128)] = true := by
  simp only [cellsOK, root088_m3_q6F_arc1_011_cell000.1, root088_m3_q6F_arc1_011_cell000.2, root088_m3_q6F_arc1_011_cell001.1, root088_m3_q6F_arc1_011_cell001.2, root088_m3_q6F_arc1_011_cell002.1, root088_m3_q6F_arc1_011_cell002.2, root088_m3_q6F_arc1_011_cell003.1, root088_m3_q6F_arc1_011_cell003.2, root088_m3_q6F_arc1_011_cell004.1, root088_m3_q6F_arc1_011_cell004.2, root088_m3_q6F_arc1_011_cell005.1, root088_m3_q6F_arc1_011_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FArc101R004

end
