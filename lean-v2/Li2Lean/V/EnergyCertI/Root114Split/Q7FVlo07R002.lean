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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo07R002

open IK

private theorem root088_m3_q7F_vlo_051_cell000 :
    qlt (54301, 128000) (1089, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (54301, 128000) (1089, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell001 :
    qlt (1089, 2560) (54599, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (1089, 2560) (54599, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell002 :
    qlt (54599, 128000) (13687, 32000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (54599, 128000) (13687, 32000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell003 :
    qlt (13687, 32000) (54897, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (13687, 32000) (54897, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell004 :
    qlt (54897, 128000) (27523, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (54897, 128000) (27523, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell005 :
    qlt (27523, 64000) (11039, 25600) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (27523, 64000) (11039, 25600)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell006 :
    qlt (11039, 25600) (3459, 8000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (11039, 25600) (3459, 8000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell007 :
    qlt (3459, 8000) (55493, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (3459, 8000) (55493, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell008 :
    qlt (55493, 128000) (27821, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (55493, 128000) (27821, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_051_cell009 :
    qlt (27821, 64000) (55791, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (27821, 64000) (55791, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (54301, 128000), (1089, 2560), (54599, 128000), (13687, 32000),
  (54897, 128000), (27523, 64000), (11039, 25600), (3459, 8000),
  (55493, 128000), (27821, 64000), (55791, 128000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_051_cell000.1, root088_m3_q7F_vlo_051_cell000.2, root088_m3_q7F_vlo_051_cell001.1, root088_m3_q7F_vlo_051_cell001.2, root088_m3_q7F_vlo_051_cell002.1, root088_m3_q7F_vlo_051_cell002.2, root088_m3_q7F_vlo_051_cell003.1, root088_m3_q7F_vlo_051_cell003.2, root088_m3_q7F_vlo_051_cell004.1, root088_m3_q7F_vlo_051_cell004.2, root088_m3_q7F_vlo_051_cell005.1, root088_m3_q7F_vlo_051_cell005.2, root088_m3_q7F_vlo_051_cell006.1, root088_m3_q7F_vlo_051_cell006.2, root088_m3_q7F_vlo_051_cell007.1, root088_m3_q7F_vlo_051_cell007.2, root088_m3_q7F_vlo_051_cell008.1, root088_m3_q7F_vlo_051_cell008.2, root088_m3_q7F_vlo_051_cell009.1, root088_m3_q7F_vlo_051_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo07R002

end
