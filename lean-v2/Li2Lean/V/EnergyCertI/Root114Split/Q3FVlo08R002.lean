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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo08R002

open IK

private theorem root088_m3_q3F_vlo_058_cell000 :
    qlt (32887, 64000) (65923, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (32887, 64000) (65923, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell001 :
    qlt (65923, 128000) (8259, 16000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (65923, 128000) (8259, 16000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell002 :
    qlt (8259, 16000) (66221, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8259, 16000) (66221, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell003 :
    qlt (66221, 128000) (6637, 12800) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (66221, 128000) (6637, 12800)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell004 :
    qlt (6637, 12800) (66519, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6637, 12800) (66519, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell005 :
    qlt (66519, 128000) (16667, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (66519, 128000) (16667, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell006 :
    qlt (16667, 32000) (66817, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (16667, 32000) (66817, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell007 :
    qlt (66817, 128000) (33483, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (66817, 128000) (33483, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell008 :
    qlt (33483, 64000) (13423, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (33483, 64000) (13423, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_058_cell009 :
    qlt (13423, 25600) (1051, 2000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (13423, 25600) (1051, 2000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (32887, 64000), (65923, 128000), (8259, 16000), (66221, 128000),
  (6637, 12800), (66519, 128000), (16667, 32000), (66817, 128000),
  (33483, 64000), (13423, 25600), (1051, 2000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_058_cell000.1, root088_m3_q3F_vlo_058_cell000.2, root088_m3_q3F_vlo_058_cell001.1, root088_m3_q3F_vlo_058_cell001.2, root088_m3_q3F_vlo_058_cell002.1, root088_m3_q3F_vlo_058_cell002.2, root088_m3_q3F_vlo_058_cell003.1, root088_m3_q3F_vlo_058_cell003.2, root088_m3_q3F_vlo_058_cell004.1, root088_m3_q3F_vlo_058_cell004.2, root088_m3_q3F_vlo_058_cell005.1, root088_m3_q3F_vlo_058_cell005.2, root088_m3_q3F_vlo_058_cell006.1, root088_m3_q3F_vlo_058_cell006.2, root088_m3_q3F_vlo_058_cell007.1, root088_m3_q3F_vlo_058_cell007.2, root088_m3_q3F_vlo_058_cell008.1, root088_m3_q3F_vlo_058_cell008.2, root088_m3_q3F_vlo_058_cell009.1, root088_m3_q3F_vlo_058_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo08R002

end
