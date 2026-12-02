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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo02R002

open IK

private theorem root088_m3_q6F_vlo_016_cell000 :
    qlt (12283, 128000) (4943, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12283, 128000) (4943, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell001 :
    qlt (4943, 51200) (777, 8000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (4943, 51200) (777, 8000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell002 :
    qlt (777, 8000) (25013, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (777, 8000) (25013, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell003 :
    qlt (25013, 256000) (12581, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25013, 256000) (12581, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell004 :
    qlt (12581, 128000) (25311, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12581, 128000) (25311, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell005 :
    qlt (25311, 256000) (1273, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25311, 256000) (1273, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell006 :
    qlt (1273, 12800) (25609, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1273, 12800) (25609, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell007 :
    qlt (25609, 256000) (12879, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25609, 256000) (12879, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell008 :
    qlt (12879, 128000) (25907, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12879, 128000) (25907, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_016_cell009 :
    qlt (25907, 256000) (3257, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25907, 256000) (3257, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (12283, 128000), (4943, 51200), (777, 8000), (25013, 256000),
  (12581, 128000), (25311, 256000), (1273, 12800), (25609, 256000),
  (12879, 128000), (25907, 256000), (3257, 32000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_016_cell000.1, root088_m3_q6F_vlo_016_cell000.2, root088_m3_q6F_vlo_016_cell001.1, root088_m3_q6F_vlo_016_cell001.2, root088_m3_q6F_vlo_016_cell002.1, root088_m3_q6F_vlo_016_cell002.2, root088_m3_q6F_vlo_016_cell003.1, root088_m3_q6F_vlo_016_cell003.2, root088_m3_q6F_vlo_016_cell004.1, root088_m3_q6F_vlo_016_cell004.2, root088_m3_q6F_vlo_016_cell005.1, root088_m3_q6F_vlo_016_cell005.2, root088_m3_q6F_vlo_016_cell006.1, root088_m3_q6F_vlo_016_cell006.2, root088_m3_q6F_vlo_016_cell007.1, root088_m3_q6F_vlo_016_cell007.2, root088_m3_q6F_vlo_016_cell008.1, root088_m3_q6F_vlo_016_cell008.2, root088_m3_q6F_vlo_016_cell009.1, root088_m3_q6F_vlo_016_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo02R002

end
