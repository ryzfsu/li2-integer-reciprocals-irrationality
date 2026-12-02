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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo07R002

open IK

private theorem root088_m3_q6F_vlo_051_cell000 :
    qlt (53407, 128000) (13389, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (53407, 128000) (13389, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell001 :
    qlt (13389, 32000) (10741, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13389, 32000) (10741, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell002 :
    qlt (10741, 25600) (26927, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10741, 25600) (26927, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell003 :
    qlt (26927, 64000) (54003, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (26927, 64000) (54003, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell004 :
    qlt (54003, 128000) (6769, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (54003, 128000) (6769, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell005 :
    qlt (6769, 16000) (54301, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6769, 16000) (54301, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell006 :
    qlt (54301, 128000) (1089, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (54301, 128000) (1089, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell007 :
    qlt (1089, 2560) (54599, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1089, 2560) (54599, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell008 :
    qlt (54599, 128000) (13687, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (54599, 128000) (13687, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_051_cell009 :
    qlt (13687, 32000) (54897, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13687, 32000) (54897, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (53407, 128000), (13389, 32000), (10741, 25600), (26927, 64000),
  (54003, 128000), (6769, 16000), (54301, 128000), (1089, 2560),
  (54599, 128000), (13687, 32000), (54897, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_051_cell000.1, root088_m3_q6F_vlo_051_cell000.2, root088_m3_q6F_vlo_051_cell001.1, root088_m3_q6F_vlo_051_cell001.2, root088_m3_q6F_vlo_051_cell002.1, root088_m3_q6F_vlo_051_cell002.2, root088_m3_q6F_vlo_051_cell003.1, root088_m3_q6F_vlo_051_cell003.2, root088_m3_q6F_vlo_051_cell004.1, root088_m3_q6F_vlo_051_cell004.2, root088_m3_q6F_vlo_051_cell005.1, root088_m3_q6F_vlo_051_cell005.2, root088_m3_q6F_vlo_051_cell006.1, root088_m3_q6F_vlo_051_cell006.2, root088_m3_q6F_vlo_051_cell007.1, root088_m3_q6F_vlo_051_cell007.2, root088_m3_q6F_vlo_051_cell008.1, root088_m3_q6F_vlo_051_cell008.2, root088_m3_q6F_vlo_051_cell009.1, root088_m3_q6F_vlo_051_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo07R002

end
