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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi01R002

open IK

private theorem root088_m3_q7F_vhi_009_cell000 :
    qlt (429, 640) (859, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (429, 640) (859, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell001 :
    qlt (859, 1280) (43, 64) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (859, 1280) (43, 64)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell002 :
    qlt (43, 64) (861, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (43, 64) (861, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell003 :
    qlt (861, 1280) (431, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (861, 1280) (431, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell004 :
    qlt (431, 640) (863, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (431, 640) (863, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell005 :
    qlt (863, 1280) (27, 40) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (863, 1280) (27, 40)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell006 :
    qlt (27, 40) (173, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (27, 40) (173, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell007 :
    qlt (173, 256) (433, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (173, 256) (433, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell008 :
    qlt (433, 640) (867, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (433, 640) (867, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_009_cell009 :
    qlt (867, 1280) (217, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (867, 1280) (217, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (429, 640), (859, 1280), (43, 64), (861, 1280),
  (431, 640), (863, 1280), (27, 40), (173, 256),
  (433, 640), (867, 1280), (217, 320)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_009_cell000.1, root088_m3_q7F_vhi_009_cell000.2, root088_m3_q7F_vhi_009_cell001.1, root088_m3_q7F_vhi_009_cell001.2, root088_m3_q7F_vhi_009_cell002.1, root088_m3_q7F_vhi_009_cell002.2, root088_m3_q7F_vhi_009_cell003.1, root088_m3_q7F_vhi_009_cell003.2, root088_m3_q7F_vhi_009_cell004.1, root088_m3_q7F_vhi_009_cell004.2, root088_m3_q7F_vhi_009_cell005.1, root088_m3_q7F_vhi_009_cell005.2, root088_m3_q7F_vhi_009_cell006.1, root088_m3_q7F_vhi_009_cell006.2, root088_m3_q7F_vhi_009_cell007.1, root088_m3_q7F_vhi_009_cell007.2, root088_m3_q7F_vhi_009_cell008.1, root088_m3_q7F_vhi_009_cell008.2, root088_m3_q7F_vhi_009_cell009.1, root088_m3_q7F_vhi_009_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi01R002

end
