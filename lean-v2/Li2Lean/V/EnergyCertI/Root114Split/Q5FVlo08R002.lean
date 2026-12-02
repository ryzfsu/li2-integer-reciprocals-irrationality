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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo08R002

open IK

private theorem root088_m3_q5F_vlo_058_cell000 :
    qlt (811, 1600) (65029, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (811, 1600) (65029, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell001 :
    qlt (65029, 128000) (32589, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (65029, 128000) (32589, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell002 :
    qlt (32589, 64000) (65327, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (32589, 64000) (65327, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell003 :
    qlt (65327, 128000) (16369, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (65327, 128000) (16369, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell004 :
    qlt (16369, 32000) (525, 1024) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (16369, 32000) (525, 1024)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell005 :
    qlt (525, 1024) (32887, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (525, 1024) (32887, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell006 :
    qlt (32887, 64000) (65923, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (32887, 64000) (65923, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell007 :
    qlt (65923, 128000) (8259, 16000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (65923, 128000) (8259, 16000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell008 :
    qlt (8259, 16000) (66221, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (8259, 16000) (66221, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_058_cell009 :
    qlt (66221, 128000) (6637, 12800) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (66221, 128000) (6637, 12800)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (811, 1600), (65029, 128000), (32589, 64000), (65327, 128000),
  (16369, 32000), (525, 1024), (32887, 64000), (65923, 128000),
  (8259, 16000), (66221, 128000), (6637, 12800)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_058_cell000.1, root088_m3_q5F_vlo_058_cell000.2, root088_m3_q5F_vlo_058_cell001.1, root088_m3_q5F_vlo_058_cell001.2, root088_m3_q5F_vlo_058_cell002.1, root088_m3_q5F_vlo_058_cell002.2, root088_m3_q5F_vlo_058_cell003.1, root088_m3_q5F_vlo_058_cell003.2, root088_m3_q5F_vlo_058_cell004.1, root088_m3_q5F_vlo_058_cell004.2, root088_m3_q5F_vlo_058_cell005.1, root088_m3_q5F_vlo_058_cell005.2, root088_m3_q5F_vlo_058_cell006.1, root088_m3_q5F_vlo_058_cell006.2, root088_m3_q5F_vlo_058_cell007.1, root088_m3_q5F_vlo_058_cell007.2, root088_m3_q5F_vlo_058_cell008.1, root088_m3_q5F_vlo_058_cell008.2, root088_m3_q5F_vlo_058_cell009.1, root088_m3_q5F_vlo_058_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo08R002

end
