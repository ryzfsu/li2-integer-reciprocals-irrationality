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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R006

open IK

private theorem root088_m3_q6F_vlo_034_cell000 :
    qlt (28077, 128000) (14113, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (28077, 128000) (14113, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell001 :
    qlt (14113, 64000) (227, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (14113, 64000) (227, 1024)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell002 :
    qlt (227, 1024) (7131, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (227, 1024) (7131, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell003 :
    qlt (7131, 32000) (28673, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (7131, 32000) (28673, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell004 :
    qlt (28673, 128000) (14411, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (28673, 128000) (14411, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell005 :
    qlt (14411, 64000) (28971, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (14411, 64000) (28971, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell006 :
    qlt (28971, 128000) (91, 400) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (28971, 128000) (91, 400)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell007 :
    qlt (91, 400) (29269, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (91, 400) (29269, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell008 :
    qlt (29269, 128000) (14709, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (29269, 128000) (14709, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_034_cell009 :
    qlt (14709, 64000) (29567, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (14709, 64000) (29567, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (28077, 128000), (14113, 64000), (227, 1024), (7131, 32000),
  (28673, 128000), (14411, 64000), (28971, 128000), (91, 400),
  (29269, 128000), (14709, 64000), (29567, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_034_cell000.1, root088_m3_q6F_vlo_034_cell000.2, root088_m3_q6F_vlo_034_cell001.1, root088_m3_q6F_vlo_034_cell001.2, root088_m3_q6F_vlo_034_cell002.1, root088_m3_q6F_vlo_034_cell002.2, root088_m3_q6F_vlo_034_cell003.1, root088_m3_q6F_vlo_034_cell003.2, root088_m3_q6F_vlo_034_cell004.1, root088_m3_q6F_vlo_034_cell004.2, root088_m3_q6F_vlo_034_cell005.1, root088_m3_q6F_vlo_034_cell005.2, root088_m3_q6F_vlo_034_cell006.1, root088_m3_q6F_vlo_034_cell006.2, root088_m3_q6F_vlo_034_cell007.1, root088_m3_q6F_vlo_034_cell007.2, root088_m3_q6F_vlo_034_cell008.1, root088_m3_q6F_vlo_034_cell008.2, root088_m3_q6F_vlo_034_cell009.1, root088_m3_q6F_vlo_034_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R006

end
