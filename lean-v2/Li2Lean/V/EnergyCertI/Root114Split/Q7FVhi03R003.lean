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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi03R003

open IK

private theorem root088_m3_q7F_vhi_024_cell000 :
    qlt (63, 80) (1009, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (63, 80) (1009, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell001 :
    qlt (1009, 1280) (101, 128) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1009, 1280) (101, 128)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell002 :
    qlt (101, 128) (1011, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (101, 128) (1011, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell003 :
    qlt (1011, 1280) (253, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1011, 1280) (253, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell004 :
    qlt (253, 320) (1013, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (253, 320) (1013, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell005 :
    qlt (1013, 1280) (507, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1013, 1280) (507, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell006 :
    qlt (507, 640) (203, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (507, 640) (203, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell007 :
    qlt (203, 256) (127, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (203, 256) (127, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell008 :
    qlt (127, 160) (1017, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (127, 160) (1017, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_024_cell009 :
    qlt (1017, 1280) (509, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1017, 1280) (509, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (63, 80), (1009, 1280), (101, 128), (1011, 1280),
  (253, 320), (1013, 1280), (507, 640), (203, 256),
  (127, 160), (1017, 1280), (509, 640)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_024_cell000.1, root088_m3_q7F_vhi_024_cell000.2, root088_m3_q7F_vhi_024_cell001.1, root088_m3_q7F_vhi_024_cell001.2, root088_m3_q7F_vhi_024_cell002.1, root088_m3_q7F_vhi_024_cell002.2, root088_m3_q7F_vhi_024_cell003.1, root088_m3_q7F_vhi_024_cell003.2, root088_m3_q7F_vhi_024_cell004.1, root088_m3_q7F_vhi_024_cell004.2, root088_m3_q7F_vhi_024_cell005.1, root088_m3_q7F_vhi_024_cell005.2, root088_m3_q7F_vhi_024_cell006.1, root088_m3_q7F_vhi_024_cell006.2, root088_m3_q7F_vhi_024_cell007.1, root088_m3_q7F_vhi_024_cell007.2, root088_m3_q7F_vhi_024_cell008.1, root088_m3_q7F_vhi_024_cell008.2, root088_m3_q7F_vhi_024_cell009.1, root088_m3_q7F_vhi_024_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi03R003

end
