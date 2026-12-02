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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R006

open IK

private theorem root088_m3_q7F_vlo_048_cell000 :
    qlt (49831, 128000) (2499, 6400) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (49831, 128000) (2499, 6400)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell001 :
    qlt (2499, 6400) (50129, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (2499, 6400) (50129, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell002 :
    qlt (50129, 128000) (25139, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (50129, 128000) (25139, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell003 :
    qlt (25139, 64000) (50427, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (25139, 64000) (50427, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell004 :
    qlt (50427, 128000) (3161, 8000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (50427, 128000) (3161, 8000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell005 :
    qlt (3161, 8000) (2029, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (3161, 8000) (2029, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell006 :
    qlt (2029, 5120) (25437, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (2029, 5120) (25437, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell007 :
    qlt (25437, 64000) (51023, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (25437, 64000) (51023, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell008 :
    qlt (51023, 128000) (12793, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (51023, 128000) (12793, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_048_cell009 :
    qlt (12793, 32000) (51321, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (12793, 32000) (51321, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (49831, 128000), (2499, 6400), (50129, 128000), (25139, 64000),
  (50427, 128000), (3161, 8000), (2029, 5120), (25437, 64000),
  (51023, 128000), (12793, 32000), (51321, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_048_cell000.1, root088_m3_q7F_vlo_048_cell000.2, root088_m3_q7F_vlo_048_cell001.1, root088_m3_q7F_vlo_048_cell001.2, root088_m3_q7F_vlo_048_cell002.1, root088_m3_q7F_vlo_048_cell002.2, root088_m3_q7F_vlo_048_cell003.1, root088_m3_q7F_vlo_048_cell003.2, root088_m3_q7F_vlo_048_cell004.1, root088_m3_q7F_vlo_048_cell004.2, root088_m3_q7F_vlo_048_cell005.1, root088_m3_q7F_vlo_048_cell005.2, root088_m3_q7F_vlo_048_cell006.1, root088_m3_q7F_vlo_048_cell006.2, root088_m3_q7F_vlo_048_cell007.1, root088_m3_q7F_vlo_048_cell007.2, root088_m3_q7F_vlo_048_cell008.1, root088_m3_q7F_vlo_048_cell008.2, root088_m3_q7F_vlo_048_cell009.1, root088_m3_q7F_vlo_048_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R006

end
