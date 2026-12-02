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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R005

open IK

private theorem root088_m3_q7F_vlo_047_cell000 :
    qlt (48341, 128000) (4849, 12800) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (48341, 128000) (4849, 12800)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell001 :
    qlt (4849, 12800) (48639, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (4849, 12800) (48639, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell002 :
    qlt (48639, 128000) (12197, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (48639, 128000) (12197, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell003 :
    qlt (12197, 32000) (48937, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (12197, 32000) (48937, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell004 :
    qlt (48937, 128000) (24543, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (48937, 128000) (24543, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell005 :
    qlt (24543, 64000) (9847, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (24543, 64000) (9847, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell006 :
    qlt (9847, 25600) (6173, 16000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (9847, 25600) (6173, 16000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell007 :
    qlt (6173, 16000) (49533, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (6173, 16000) (49533, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell008 :
    qlt (49533, 128000) (24841, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (49533, 128000) (24841, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_047_cell009 :
    qlt (24841, 64000) (49831, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (24841, 64000) (49831, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (48341, 128000), (4849, 12800), (48639, 128000), (12197, 32000),
  (48937, 128000), (24543, 64000), (9847, 25600), (6173, 16000),
  (49533, 128000), (24841, 64000), (49831, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_047_cell000.1, root088_m3_q7F_vlo_047_cell000.2, root088_m3_q7F_vlo_047_cell001.1, root088_m3_q7F_vlo_047_cell001.2, root088_m3_q7F_vlo_047_cell002.1, root088_m3_q7F_vlo_047_cell002.2, root088_m3_q7F_vlo_047_cell003.1, root088_m3_q7F_vlo_047_cell003.2, root088_m3_q7F_vlo_047_cell004.1, root088_m3_q7F_vlo_047_cell004.2, root088_m3_q7F_vlo_047_cell005.1, root088_m3_q7F_vlo_047_cell005.2, root088_m3_q7F_vlo_047_cell006.1, root088_m3_q7F_vlo_047_cell006.2, root088_m3_q7F_vlo_047_cell007.1, root088_m3_q7F_vlo_047_cell007.2, root088_m3_q7F_vlo_047_cell008.1, root088_m3_q7F_vlo_047_cell008.2, root088_m3_q7F_vlo_047_cell009.1, root088_m3_q7F_vlo_047_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R005

end
