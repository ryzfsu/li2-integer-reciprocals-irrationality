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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo06R005

open IK

private theorem root088_m3_q6F_vlo_047_cell000 :
    qlt (47447, 128000) (11899, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (47447, 128000) (11899, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell001 :
    qlt (11899, 32000) (9549, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (11899, 32000) (9549, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell002 :
    qlt (9549, 25600) (23947, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (9549, 25600) (23947, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell003 :
    qlt (23947, 64000) (48043, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (23947, 64000) (48043, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell004 :
    qlt (48043, 128000) (753, 2000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (48043, 128000) (753, 2000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell005 :
    qlt (753, 2000) (48341, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (753, 2000) (48341, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell006 :
    qlt (48341, 128000) (4849, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (48341, 128000) (4849, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell007 :
    qlt (4849, 12800) (48639, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (4849, 12800) (48639, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell008 :
    qlt (48639, 128000) (12197, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (48639, 128000) (12197, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_047_cell009 :
    qlt (12197, 32000) (48937, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12197, 32000) (48937, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (47447, 128000), (11899, 32000), (9549, 25600), (23947, 64000),
  (48043, 128000), (753, 2000), (48341, 128000), (4849, 12800),
  (48639, 128000), (12197, 32000), (48937, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_047_cell000.1, root088_m3_q6F_vlo_047_cell000.2, root088_m3_q6F_vlo_047_cell001.1, root088_m3_q6F_vlo_047_cell001.2, root088_m3_q6F_vlo_047_cell002.1, root088_m3_q6F_vlo_047_cell002.2, root088_m3_q6F_vlo_047_cell003.1, root088_m3_q6F_vlo_047_cell003.2, root088_m3_q6F_vlo_047_cell004.1, root088_m3_q6F_vlo_047_cell004.2, root088_m3_q6F_vlo_047_cell005.1, root088_m3_q6F_vlo_047_cell005.2, root088_m3_q6F_vlo_047_cell006.1, root088_m3_q6F_vlo_047_cell006.2, root088_m3_q6F_vlo_047_cell007.1, root088_m3_q6F_vlo_047_cell007.2, root088_m3_q6F_vlo_047_cell008.1, root088_m3_q6F_vlo_047_cell008.2, root088_m3_q6F_vlo_047_cell009.1, root088_m3_q6F_vlo_047_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo06R005

end
