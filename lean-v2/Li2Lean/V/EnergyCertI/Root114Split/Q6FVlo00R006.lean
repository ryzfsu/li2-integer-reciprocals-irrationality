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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo00R006

open IK

private theorem root088_m3_q6F_vlo_006_cell000 :
    qlt (4833, 128000) (1963, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (4833, 128000) (1963, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell001 :
    qlt (1963, 51200) (2491, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1963, 51200) (2491, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell002 :
    qlt (2491, 64000) (10113, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2491, 64000) (10113, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell003 :
    qlt (10113, 256000) (5131, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10113, 256000) (5131, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell004 :
    qlt (5131, 128000) (10411, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (5131, 128000) (10411, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell005 :
    qlt (10411, 256000) (33, 800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10411, 256000) (33, 800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell006 :
    qlt (33, 800) (10709, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (33, 800) (10709, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell007 :
    qlt (10709, 256000) (5429, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10709, 256000) (5429, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell008 :
    qlt (5429, 128000) (11007, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (5429, 128000) (11007, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_006_cell009 :
    qlt (11007, 256000) (2789, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (11007, 256000) (2789, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (4833, 128000), (1963, 51200), (2491, 64000), (10113, 256000),
  (5131, 128000), (10411, 256000), (33, 800), (10709, 256000),
  (5429, 128000), (11007, 256000), (2789, 64000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_006_cell000.1, root088_m3_q6F_vlo_006_cell000.2, root088_m3_q6F_vlo_006_cell001.1, root088_m3_q6F_vlo_006_cell001.2, root088_m3_q6F_vlo_006_cell002.1, root088_m3_q6F_vlo_006_cell002.2, root088_m3_q6F_vlo_006_cell003.1, root088_m3_q6F_vlo_006_cell003.2, root088_m3_q6F_vlo_006_cell004.1, root088_m3_q6F_vlo_006_cell004.2, root088_m3_q6F_vlo_006_cell005.1, root088_m3_q6F_vlo_006_cell005.2, root088_m3_q6F_vlo_006_cell006.1, root088_m3_q6F_vlo_006_cell006.2, root088_m3_q6F_vlo_006_cell007.1, root088_m3_q6F_vlo_006_cell007.2, root088_m3_q6F_vlo_006_cell008.1, root088_m3_q6F_vlo_006_cell008.2, root088_m3_q6F_vlo_006_cell009.1, root088_m3_q6F_vlo_006_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo00R006

end
