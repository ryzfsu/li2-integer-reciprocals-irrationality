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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo02R003

open IK

private theorem root088_m3_q7F_vlo_017_cell000 :
    qlt (5241, 51200) (13177, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (5241, 51200) (13177, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell001 :
    qlt (13177, 128000) (26503, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (13177, 128000) (26503, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell002 :
    qlt (26503, 256000) (6663, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (26503, 256000) (6663, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell003 :
    qlt (6663, 64000) (26801, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (6663, 64000) (26801, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell004 :
    qlt (26801, 256000) (539, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (26801, 256000) (539, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell005 :
    qlt (539, 5120) (27099, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (539, 5120) (27099, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell006 :
    qlt (27099, 256000) (1703, 16000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (27099, 256000) (1703, 16000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell007 :
    qlt (1703, 16000) (27397, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (1703, 16000) (27397, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell008 :
    qlt (27397, 256000) (13773, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (27397, 256000) (13773, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_017_cell009 :
    qlt (13773, 128000) (5539, 51200) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (13773, 128000) (5539, 51200)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (5241, 51200), (13177, 128000), (26503, 256000), (6663, 64000),
  (26801, 256000), (539, 5120), (27099, 256000), (1703, 16000),
  (27397, 256000), (13773, 128000), (5539, 51200)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_017_cell000.1, root088_m3_q7F_vlo_017_cell000.2, root088_m3_q7F_vlo_017_cell001.1, root088_m3_q7F_vlo_017_cell001.2, root088_m3_q7F_vlo_017_cell002.1, root088_m3_q7F_vlo_017_cell002.2, root088_m3_q7F_vlo_017_cell003.1, root088_m3_q7F_vlo_017_cell003.2, root088_m3_q7F_vlo_017_cell004.1, root088_m3_q7F_vlo_017_cell004.2, root088_m3_q7F_vlo_017_cell005.1, root088_m3_q7F_vlo_017_cell005.2, root088_m3_q7F_vlo_017_cell006.1, root088_m3_q7F_vlo_017_cell006.2, root088_m3_q7F_vlo_017_cell007.1, root088_m3_q7F_vlo_017_cell007.2, root088_m3_q7F_vlo_017_cell008.1, root088_m3_q7F_vlo_017_cell008.2, root088_m3_q7F_vlo_017_cell009.1, root088_m3_q7F_vlo_017_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo02R003

end
