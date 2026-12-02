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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi03R006

open IK

private theorem root088_m3_q5F_vhi_027_cell000 :
    qlt (519, 640) (1039, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (519, 640) (1039, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell001 :
    qlt (1039, 1280) (13, 16) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1039, 1280) (13, 16)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell002 :
    qlt (13, 16) (1041, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (13, 16) (1041, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell003 :
    qlt (1041, 1280) (521, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1041, 1280) (521, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell004 :
    qlt (521, 640) (1043, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (521, 640) (1043, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell005 :
    qlt (1043, 1280) (261, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1043, 1280) (261, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell006 :
    qlt (261, 320) (209, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (261, 320) (209, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell007 :
    qlt (209, 256) (523, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (209, 256) (523, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell008 :
    qlt (523, 640) (1047, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (523, 640) (1047, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_027_cell009 :
    qlt (1047, 1280) (131, 160) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1047, 1280) (131, 160)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (519, 640), (1039, 1280), (13, 16), (1041, 1280),
  (521, 640), (1043, 1280), (261, 320), (209, 256),
  (523, 640), (1047, 1280), (131, 160)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_027_cell000.1, root088_m3_q5F_vhi_027_cell000.2, root088_m3_q5F_vhi_027_cell001.1, root088_m3_q5F_vhi_027_cell001.2, root088_m3_q5F_vhi_027_cell002.1, root088_m3_q5F_vhi_027_cell002.2, root088_m3_q5F_vhi_027_cell003.1, root088_m3_q5F_vhi_027_cell003.2, root088_m3_q5F_vhi_027_cell004.1, root088_m3_q5F_vhi_027_cell004.2, root088_m3_q5F_vhi_027_cell005.1, root088_m3_q5F_vhi_027_cell005.2, root088_m3_q5F_vhi_027_cell006.1, root088_m3_q5F_vhi_027_cell006.2, root088_m3_q5F_vhi_027_cell007.1, root088_m3_q5F_vhi_027_cell007.2, root088_m3_q5F_vhi_027_cell008.1, root088_m3_q5F_vhi_027_cell008.2, root088_m3_q5F_vhi_027_cell009.1, root088_m3_q5F_vhi_027_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi03R006

end
