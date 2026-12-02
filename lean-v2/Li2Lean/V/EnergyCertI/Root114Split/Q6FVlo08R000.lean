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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo08R000

open IK

private theorem root088_m3_q6F_vlo_056_cell000 :
    qlt (60857, 128000) (30503, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (60857, 128000) (30503, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell001 :
    qlt (30503, 64000) (12231, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (30503, 64000) (12231, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell002 :
    qlt (12231, 25600) (7663, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12231, 25600) (7663, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell003 :
    qlt (7663, 16000) (61453, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7663, 16000) (61453, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell004 :
    qlt (61453, 128000) (30801, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (61453, 128000) (30801, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell005 :
    qlt (30801, 64000) (61751, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (30801, 64000) (61751, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell006 :
    qlt (61751, 128000) (619, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (61751, 128000) (619, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell007 :
    qlt (619, 1280) (62049, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (619, 1280) (62049, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell008 :
    qlt (62049, 128000) (31099, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (62049, 128000) (31099, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_056_cell009 :
    qlt (31099, 64000) (62347, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (31099, 64000) (62347, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (60857, 128000), (30503, 64000), (12231, 25600), (7663, 16000),
  (61453, 128000), (30801, 64000), (61751, 128000), (619, 1280),
  (62049, 128000), (31099, 64000), (62347, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_056_cell000.1, root088_m3_q6F_vlo_056_cell000.2, root088_m3_q6F_vlo_056_cell001.1, root088_m3_q6F_vlo_056_cell001.2, root088_m3_q6F_vlo_056_cell002.1, root088_m3_q6F_vlo_056_cell002.2, root088_m3_q6F_vlo_056_cell003.1, root088_m3_q6F_vlo_056_cell003.2, root088_m3_q6F_vlo_056_cell004.1, root088_m3_q6F_vlo_056_cell004.2, root088_m3_q6F_vlo_056_cell005.1, root088_m3_q6F_vlo_056_cell005.2, root088_m3_q6F_vlo_056_cell006.1, root088_m3_q6F_vlo_056_cell006.2, root088_m3_q6F_vlo_056_cell007.1, root088_m3_q6F_vlo_056_cell007.2, root088_m3_q6F_vlo_056_cell008.1, root088_m3_q6F_vlo_056_cell008.2, root088_m3_q6F_vlo_056_cell009.1, root088_m3_q6F_vlo_056_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo08R000

end
