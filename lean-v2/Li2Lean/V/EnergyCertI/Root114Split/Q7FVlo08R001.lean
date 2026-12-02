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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo08R001

open IK

private theorem root088_m3_q7F_vlo_057_cell000 :
    qlt (63241, 128000) (6339, 12800) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (63241, 128000) (6339, 12800)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell001 :
    qlt (6339, 12800) (63539, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (6339, 12800) (63539, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell002 :
    qlt (63539, 128000) (7961, 16000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (63539, 128000) (7961, 16000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell003 :
    qlt (7961, 16000) (63837, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (7961, 16000) (63837, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell004 :
    qlt (63837, 128000) (31993, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (63837, 128000) (31993, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell005 :
    qlt (31993, 64000) (12827, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (31993, 64000) (12827, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell006 :
    qlt (12827, 25600) (16071, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (12827, 25600) (16071, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell007 :
    qlt (16071, 32000) (64433, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (16071, 32000) (64433, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell008 :
    qlt (64433, 128000) (32291, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (64433, 128000) (32291, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_057_cell009 :
    qlt (32291, 64000) (64731, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (32291, 64000) (64731, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (63241, 128000), (6339, 12800), (63539, 128000), (7961, 16000),
  (63837, 128000), (31993, 64000), (12827, 25600), (16071, 32000),
  (64433, 128000), (32291, 64000), (64731, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_057_cell000.1, root088_m3_q7F_vlo_057_cell000.2, root088_m3_q7F_vlo_057_cell001.1, root088_m3_q7F_vlo_057_cell001.2, root088_m3_q7F_vlo_057_cell002.1, root088_m3_q7F_vlo_057_cell002.2, root088_m3_q7F_vlo_057_cell003.1, root088_m3_q7F_vlo_057_cell003.2, root088_m3_q7F_vlo_057_cell004.1, root088_m3_q7F_vlo_057_cell004.2, root088_m3_q7F_vlo_057_cell005.1, root088_m3_q7F_vlo_057_cell005.2, root088_m3_q7F_vlo_057_cell006.1, root088_m3_q7F_vlo_057_cell006.2, root088_m3_q7F_vlo_057_cell007.1, root088_m3_q7F_vlo_057_cell007.2, root088_m3_q7F_vlo_057_cell008.1, root088_m3_q7F_vlo_057_cell008.2, root088_m3_q7F_vlo_057_cell009.1, root088_m3_q7F_vlo_057_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo08R001

end
