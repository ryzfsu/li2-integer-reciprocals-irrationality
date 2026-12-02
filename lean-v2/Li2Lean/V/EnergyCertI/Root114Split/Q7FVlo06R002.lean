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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R002

open IK

private theorem root088_m3_q7F_vlo_044_cell000 :
    qlt (43871, 128000) (2201, 6400) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (43871, 128000) (2201, 6400)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell001 :
    qlt (2201, 6400) (44169, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (2201, 6400) (44169, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell002 :
    qlt (44169, 128000) (22159, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (44169, 128000) (22159, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell003 :
    qlt (22159, 64000) (44467, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (22159, 64000) (44467, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell004 :
    qlt (44467, 128000) (5577, 16000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (44467, 128000) (5577, 16000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell005 :
    qlt (5577, 16000) (8953, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (5577, 16000) (8953, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell006 :
    qlt (8953, 25600) (22457, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (8953, 25600) (22457, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell007 :
    qlt (22457, 64000) (45063, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (22457, 64000) (45063, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell008 :
    qlt (45063, 128000) (11303, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (45063, 128000) (11303, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_044_cell009 :
    qlt (11303, 32000) (45361, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (11303, 32000) (45361, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (43871, 128000), (2201, 6400), (44169, 128000), (22159, 64000),
  (44467, 128000), (5577, 16000), (8953, 25600), (22457, 64000),
  (45063, 128000), (11303, 32000), (45361, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_044_cell000.1, root088_m3_q7F_vlo_044_cell000.2, root088_m3_q7F_vlo_044_cell001.1, root088_m3_q7F_vlo_044_cell001.2, root088_m3_q7F_vlo_044_cell002.1, root088_m3_q7F_vlo_044_cell002.2, root088_m3_q7F_vlo_044_cell003.1, root088_m3_q7F_vlo_044_cell003.2, root088_m3_q7F_vlo_044_cell004.1, root088_m3_q7F_vlo_044_cell004.2, root088_m3_q7F_vlo_044_cell005.1, root088_m3_q7F_vlo_044_cell005.2, root088_m3_q7F_vlo_044_cell006.1, root088_m3_q7F_vlo_044_cell006.2, root088_m3_q7F_vlo_044_cell007.1, root088_m3_q7F_vlo_044_cell007.2, root088_m3_q7F_vlo_044_cell008.1, root088_m3_q7F_vlo_044_cell008.2, root088_m3_q7F_vlo_044_cell009.1, root088_m3_q7F_vlo_044_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo06R002

end
