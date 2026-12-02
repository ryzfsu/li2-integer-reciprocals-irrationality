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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi01R006

open IK

private theorem root088_m3_q7F_vhi_013_cell000 :
    qlt (449, 640) (899, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (449, 640) (899, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell001 :
    qlt (899, 1280) (45, 64) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (899, 1280) (45, 64)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell002 :
    qlt (45, 64) (901, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (45, 64) (901, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell003 :
    qlt (901, 1280) (451, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (901, 1280) (451, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell004 :
    qlt (451, 640) (903, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (451, 640) (903, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell005 :
    qlt (903, 1280) (113, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (903, 1280) (113, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell006 :
    qlt (113, 160) (181, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (113, 160) (181, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell007 :
    qlt (181, 256) (453, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (181, 256) (453, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell008 :
    qlt (453, 640) (907, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (453, 640) (907, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_013_cell009 :
    qlt (907, 1280) (227, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (907, 1280) (227, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (449, 640), (899, 1280), (45, 64), (901, 1280),
  (451, 640), (903, 1280), (113, 160), (181, 256),
  (453, 640), (907, 1280), (227, 320)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_013_cell000.1, root088_m3_q7F_vhi_013_cell000.2, root088_m3_q7F_vhi_013_cell001.1, root088_m3_q7F_vhi_013_cell001.2, root088_m3_q7F_vhi_013_cell002.1, root088_m3_q7F_vhi_013_cell002.2, root088_m3_q7F_vhi_013_cell003.1, root088_m3_q7F_vhi_013_cell003.2, root088_m3_q7F_vhi_013_cell004.1, root088_m3_q7F_vhi_013_cell004.2, root088_m3_q7F_vhi_013_cell005.1, root088_m3_q7F_vhi_013_cell005.2, root088_m3_q7F_vhi_013_cell006.1, root088_m3_q7F_vhi_013_cell006.2, root088_m3_q7F_vhi_013_cell007.1, root088_m3_q7F_vhi_013_cell007.2, root088_m3_q7F_vhi_013_cell008.1, root088_m3_q7F_vhi_013_cell008.2, root088_m3_q7F_vhi_013_cell009.1, root088_m3_q7F_vhi_013_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi01R006

end
