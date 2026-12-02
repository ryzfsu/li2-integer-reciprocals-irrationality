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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo01R004

open IK

private theorem root088_m3_q5F_vlo_011_cell000 :
    qlt (3453, 51200) (8707, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (3453, 51200) (8707, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell001 :
    qlt (8707, 128000) (17563, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (8707, 128000) (17563, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell002 :
    qlt (17563, 256000) (1107, 16000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (17563, 256000) (1107, 16000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell003 :
    qlt (1107, 16000) (17861, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (1107, 16000) (17861, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell004 :
    qlt (17861, 256000) (1801, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (17861, 256000) (1801, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell005 :
    qlt (1801, 25600) (18159, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (1801, 25600) (18159, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell006 :
    qlt (18159, 256000) (4577, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (18159, 256000) (4577, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell007 :
    qlt (4577, 64000) (18457, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (4577, 64000) (18457, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell008 :
    qlt (18457, 256000) (9303, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (18457, 256000) (9303, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_011_cell009 :
    qlt (9303, 128000) (3751, 51200) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (9303, 128000) (3751, 51200)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (3453, 51200), (8707, 128000), (17563, 256000), (1107, 16000),
  (17861, 256000), (1801, 25600), (18159, 256000), (4577, 64000),
  (18457, 256000), (9303, 128000), (3751, 51200)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_011_cell000.1, root088_m3_q5F_vlo_011_cell000.2, root088_m3_q5F_vlo_011_cell001.1, root088_m3_q5F_vlo_011_cell001.2, root088_m3_q5F_vlo_011_cell002.1, root088_m3_q5F_vlo_011_cell002.2, root088_m3_q5F_vlo_011_cell003.1, root088_m3_q5F_vlo_011_cell003.2, root088_m3_q5F_vlo_011_cell004.1, root088_m3_q5F_vlo_011_cell004.2, root088_m3_q5F_vlo_011_cell005.1, root088_m3_q5F_vlo_011_cell005.2, root088_m3_q5F_vlo_011_cell006.1, root088_m3_q5F_vlo_011_cell006.2, root088_m3_q5F_vlo_011_cell007.1, root088_m3_q5F_vlo_011_cell007.2, root088_m3_q5F_vlo_011_cell008.1, root088_m3_q5F_vlo_011_cell008.2, root088_m3_q5F_vlo_011_cell009.1, root088_m3_q5F_vlo_011_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo01R004

end
