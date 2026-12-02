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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi05R003

open IK

private theorem root088_m3_q7F_vhi_038_cell000 :
    qlt (287, 320) (1149, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (287, 320) (1149, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell001 :
    qlt (1149, 1280) (115, 128) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1149, 1280) (115, 128)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell002 :
    qlt (115, 128) (1151, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (115, 128) (1151, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell003 :
    qlt (1151, 1280) (9, 10) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1151, 1280) (9, 10)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell004 :
    qlt (9, 10) (1153, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (9, 10) (1153, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell005 :
    qlt (1153, 1280) (577, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1153, 1280) (577, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell006 :
    qlt (577, 640) (231, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (577, 640) (231, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell007 :
    qlt (231, 256) (289, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (231, 256) (289, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell008 :
    qlt (289, 320) (1157, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (289, 320) (1157, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_038_cell009 :
    qlt (1157, 1280) (579, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1157, 1280) (579, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (287, 320), (1149, 1280), (115, 128), (1151, 1280),
  (9, 10), (1153, 1280), (577, 640), (231, 256),
  (289, 320), (1157, 1280), (579, 640)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_038_cell000.1, root088_m3_q7F_vhi_038_cell000.2, root088_m3_q7F_vhi_038_cell001.1, root088_m3_q7F_vhi_038_cell001.2, root088_m3_q7F_vhi_038_cell002.1, root088_m3_q7F_vhi_038_cell002.2, root088_m3_q7F_vhi_038_cell003.1, root088_m3_q7F_vhi_038_cell003.2, root088_m3_q7F_vhi_038_cell004.1, root088_m3_q7F_vhi_038_cell004.2, root088_m3_q7F_vhi_038_cell005.1, root088_m3_q7F_vhi_038_cell005.2, root088_m3_q7F_vhi_038_cell006.1, root088_m3_q7F_vhi_038_cell006.2, root088_m3_q7F_vhi_038_cell007.1, root088_m3_q7F_vhi_038_cell007.2, root088_m3_q7F_vhi_038_cell008.1, root088_m3_q7F_vhi_038_cell008.2, root088_m3_q7F_vhi_038_cell009.1, root088_m3_q7F_vhi_038_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi05R003

end
