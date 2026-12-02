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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo06R001

open IK

private theorem root088_m3_q6F_vlo_043_cell000 :
    qlt (41487, 128000) (10409, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (41487, 128000) (10409, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell001 :
    qlt (10409, 32000) (8357, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10409, 32000) (8357, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell002 :
    qlt (8357, 25600) (20967, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (8357, 25600) (20967, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell003 :
    qlt (20967, 64000) (42083, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (20967, 64000) (42083, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell004 :
    qlt (42083, 128000) (5279, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (42083, 128000) (5279, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell005 :
    qlt (5279, 16000) (42381, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (5279, 16000) (42381, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell006 :
    qlt (42381, 128000) (4253, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (42381, 128000) (4253, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell007 :
    qlt (4253, 12800) (42679, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (4253, 12800) (42679, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell008 :
    qlt (42679, 128000) (10707, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (42679, 128000) (10707, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_043_cell009 :
    qlt (10707, 32000) (42977, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10707, 32000) (42977, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (41487, 128000), (10409, 32000), (8357, 25600), (20967, 64000),
  (42083, 128000), (5279, 16000), (42381, 128000), (4253, 12800),
  (42679, 128000), (10707, 32000), (42977, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_043_cell000.1, root088_m3_q6F_vlo_043_cell000.2, root088_m3_q6F_vlo_043_cell001.1, root088_m3_q6F_vlo_043_cell001.2, root088_m3_q6F_vlo_043_cell002.1, root088_m3_q6F_vlo_043_cell002.2, root088_m3_q6F_vlo_043_cell003.1, root088_m3_q6F_vlo_043_cell003.2, root088_m3_q6F_vlo_043_cell004.1, root088_m3_q6F_vlo_043_cell004.2, root088_m3_q6F_vlo_043_cell005.1, root088_m3_q6F_vlo_043_cell005.2, root088_m3_q6F_vlo_043_cell006.1, root088_m3_q6F_vlo_043_cell006.2, root088_m3_q6F_vlo_043_cell007.1, root088_m3_q6F_vlo_043_cell007.2, root088_m3_q6F_vlo_043_cell008.1, root088_m3_q6F_vlo_043_cell008.2, root088_m3_q6F_vlo_043_cell009.1, root088_m3_q6F_vlo_043_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo06R001

end
