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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R001

open IK

private theorem root088_m3_q5F_vhi_036_cell000 :
    qlt (141, 160) (1129, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (141, 160) (1129, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell001 :
    qlt (1129, 1280) (113, 128) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1129, 1280) (113, 128)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell002 :
    qlt (113, 128) (1131, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (113, 128) (1131, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell003 :
    qlt (1131, 1280) (283, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1131, 1280) (283, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell004 :
    qlt (283, 320) (1133, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (283, 320) (1133, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell005 :
    qlt (1133, 1280) (567, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1133, 1280) (567, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell006 :
    qlt (567, 640) (227, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (567, 640) (227, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell007 :
    qlt (227, 256) (71, 80) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (227, 256) (71, 80)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell008 :
    qlt (71, 80) (1137, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (71, 80) (1137, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_036_cell009 :
    qlt (1137, 1280) (569, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1137, 1280) (569, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (141, 160), (1129, 1280), (113, 128), (1131, 1280),
  (283, 320), (1133, 1280), (567, 640), (227, 256),
  (71, 80), (1137, 1280), (569, 640)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_036_cell000.1, root088_m3_q5F_vhi_036_cell000.2, root088_m3_q5F_vhi_036_cell001.1, root088_m3_q5F_vhi_036_cell001.2, root088_m3_q5F_vhi_036_cell002.1, root088_m3_q5F_vhi_036_cell002.2, root088_m3_q5F_vhi_036_cell003.1, root088_m3_q5F_vhi_036_cell003.2, root088_m3_q5F_vhi_036_cell004.1, root088_m3_q5F_vhi_036_cell004.2, root088_m3_q5F_vhi_036_cell005.1, root088_m3_q5F_vhi_036_cell005.2, root088_m3_q5F_vhi_036_cell006.1, root088_m3_q5F_vhi_036_cell006.2, root088_m3_q5F_vhi_036_cell007.1, root088_m3_q5F_vhi_036_cell007.2, root088_m3_q5F_vhi_036_cell008.1, root088_m3_q5F_vhi_036_cell008.2, root088_m3_q5F_vhi_036_cell009.1, root088_m3_q5F_vhi_036_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R001

end
