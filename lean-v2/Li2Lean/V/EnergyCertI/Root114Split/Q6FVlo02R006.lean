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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo02R006

open IK

private theorem root088_m3_q6F_vlo_020_cell000 :
    qlt (15263, 128000) (1227, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (15263, 128000) (1227, 10240)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell001 :
    qlt (1227, 10240) (3853, 32000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1227, 10240) (3853, 32000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell002 :
    qlt (3853, 32000) (30973, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3853, 32000) (30973, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell003 :
    qlt (30973, 256000) (15561, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (30973, 256000) (15561, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell004 :
    qlt (15561, 128000) (31271, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (15561, 128000) (31271, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell005 :
    qlt (31271, 256000) (1571, 12800) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (31271, 256000) (1571, 12800)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell006 :
    qlt (1571, 12800) (31569, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1571, 12800) (31569, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell007 :
    qlt (31569, 256000) (15859, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (31569, 256000) (15859, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell008 :
    qlt (15859, 128000) (31867, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (15859, 128000) (31867, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_020_cell009 :
    qlt (31867, 256000) (2001, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (31867, 256000) (2001, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (15263, 128000), (1227, 10240), (3853, 32000), (30973, 256000),
  (15561, 128000), (31271, 256000), (1571, 12800), (31569, 256000),
  (15859, 128000), (31867, 256000), (2001, 16000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_020_cell000.1, root088_m3_q6F_vlo_020_cell000.2, root088_m3_q6F_vlo_020_cell001.1, root088_m3_q6F_vlo_020_cell001.2, root088_m3_q6F_vlo_020_cell002.1, root088_m3_q6F_vlo_020_cell002.2, root088_m3_q6F_vlo_020_cell003.1, root088_m3_q6F_vlo_020_cell003.2, root088_m3_q6F_vlo_020_cell004.1, root088_m3_q6F_vlo_020_cell004.2, root088_m3_q6F_vlo_020_cell005.1, root088_m3_q6F_vlo_020_cell005.2, root088_m3_q6F_vlo_020_cell006.1, root088_m3_q6F_vlo_020_cell006.2, root088_m3_q6F_vlo_020_cell007.1, root088_m3_q6F_vlo_020_cell007.2, root088_m3_q6F_vlo_020_cell008.1, root088_m3_q6F_vlo_020_cell008.2, root088_m3_q6F_vlo_020_cell009.1, root088_m3_q6F_vlo_020_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo02R006

end
