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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R003

open IK

private theorem root088_m3_q7F_vlo_045_cell000 :
    qlt (45361, 128000) (4551, 12800) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (45361, 128000) (4551, 12800)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell001 :
    qlt (4551, 12800) (45659, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (4551, 12800) (45659, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell002 :
    qlt (45659, 128000) (2863, 8000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (45659, 128000) (2863, 8000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell003 :
    qlt (2863, 8000) (45957, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (2863, 8000) (45957, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell004 :
    qlt (45957, 128000) (23053, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (45957, 128000) (23053, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell005 :
    qlt (23053, 64000) (9251, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (23053, 64000) (9251, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell006 :
    qlt (9251, 25600) (11601, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (9251, 25600) (11601, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell007 :
    qlt (11601, 32000) (46553, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (11601, 32000) (46553, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell008 :
    qlt (46553, 128000) (23351, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (46553, 128000) (23351, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_045_cell009 :
    qlt (23351, 64000) (46851, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (23351, 64000) (46851, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (45361, 128000), (4551, 12800), (45659, 128000), (2863, 8000),
  (45957, 128000), (23053, 64000), (9251, 25600), (11601, 32000),
  (46553, 128000), (23351, 64000), (46851, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_045_cell000.1, root088_m3_q7F_vlo_045_cell000.2, root088_m3_q7F_vlo_045_cell001.1, root088_m3_q7F_vlo_045_cell001.2, root088_m3_q7F_vlo_045_cell002.1, root088_m3_q7F_vlo_045_cell002.2, root088_m3_q7F_vlo_045_cell003.1, root088_m3_q7F_vlo_045_cell003.2, root088_m3_q7F_vlo_045_cell004.1, root088_m3_q7F_vlo_045_cell004.2, root088_m3_q7F_vlo_045_cell005.1, root088_m3_q7F_vlo_045_cell005.2, root088_m3_q7F_vlo_045_cell006.1, root088_m3_q7F_vlo_045_cell006.2, root088_m3_q7F_vlo_045_cell007.1, root088_m3_q7F_vlo_045_cell007.2, root088_m3_q7F_vlo_045_cell008.1, root088_m3_q7F_vlo_045_cell008.2, root088_m3_q7F_vlo_045_cell009.1, root088_m3_q7F_vlo_045_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R003

end
