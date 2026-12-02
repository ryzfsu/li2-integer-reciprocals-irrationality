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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo00R004

open IK

private theorem root088_m3_q6F_vlo_004_cell000 :
    qlt (3343, 128000) (1367, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3343, 128000) (1367, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell001 :
    qlt (1367, 51200) (873, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1367, 51200) (873, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell002 :
    qlt (873, 32000) (7133, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (873, 32000) (7133, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell003 :
    qlt (7133, 256000) (3641, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7133, 256000) (3641, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell004 :
    qlt (3641, 128000) (7431, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3641, 128000) (7431, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell005 :
    qlt (7431, 256000) (379, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7431, 256000) (379, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell006 :
    qlt (379, 12800) (7729, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (379, 12800) (7729, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell007 :
    qlt (7729, 256000) (3939, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7729, 256000) (3939, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell008 :
    qlt (3939, 128000) (8027, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3939, 128000) (8027, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_004_cell009 :
    qlt (8027, 256000) (511, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (8027, 256000) (511, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (3343, 128000), (1367, 51200), (873, 32000), (7133, 256000),
  (3641, 128000), (7431, 256000), (379, 12800), (7729, 256000),
  (3939, 128000), (8027, 256000), (511, 16000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_004_cell000.1, root088_m3_q6F_vlo_004_cell000.2, root088_m3_q6F_vlo_004_cell001.1, root088_m3_q6F_vlo_004_cell001.2, root088_m3_q6F_vlo_004_cell002.1, root088_m3_q6F_vlo_004_cell002.2, root088_m3_q6F_vlo_004_cell003.1, root088_m3_q6F_vlo_004_cell003.2, root088_m3_q6F_vlo_004_cell004.1, root088_m3_q6F_vlo_004_cell004.2, root088_m3_q6F_vlo_004_cell005.1, root088_m3_q6F_vlo_004_cell005.2, root088_m3_q6F_vlo_004_cell006.1, root088_m3_q6F_vlo_004_cell006.2, root088_m3_q6F_vlo_004_cell007.1, root088_m3_q6F_vlo_004_cell007.2, root088_m3_q6F_vlo_004_cell008.1, root088_m3_q6F_vlo_004_cell008.2, root088_m3_q6F_vlo_004_cell009.1, root088_m3_q6F_vlo_004_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo00R004

end
