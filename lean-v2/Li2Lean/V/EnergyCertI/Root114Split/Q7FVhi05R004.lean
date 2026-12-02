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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi05R004

open IK

private theorem root088_m3_q7F_vhi_039_cell000 :
    qlt (579, 640) (1159, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (579, 640) (1159, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell001 :
    qlt (1159, 1280) (29, 32) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1159, 1280) (29, 32)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell002 :
    qlt (29, 32) (1161, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (29, 32) (1161, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell003 :
    qlt (1161, 1280) (581, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1161, 1280) (581, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell004 :
    qlt (581, 640) (1163, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (581, 640) (1163, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell005 :
    qlt (1163, 1280) (291, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1163, 1280) (291, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell006 :
    qlt (291, 320) (2329, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (291, 320) (2329, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell007 :
    qlt (2329, 2560) (233, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2329, 2560) (233, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell008 :
    qlt (233, 256) (2331, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (233, 256) (2331, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_039_cell009 :
    qlt (2331, 2560) (583, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2331, 2560) (583, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (579, 640), (1159, 1280), (29, 32), (1161, 1280),
  (581, 640), (1163, 1280), (291, 320), (2329, 2560),
  (233, 256), (2331, 2560), (583, 640)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_039_cell000.1, root088_m3_q7F_vhi_039_cell000.2, root088_m3_q7F_vhi_039_cell001.1, root088_m3_q7F_vhi_039_cell001.2, root088_m3_q7F_vhi_039_cell002.1, root088_m3_q7F_vhi_039_cell002.2, root088_m3_q7F_vhi_039_cell003.1, root088_m3_q7F_vhi_039_cell003.2, root088_m3_q7F_vhi_039_cell004.1, root088_m3_q7F_vhi_039_cell004.2, root088_m3_q7F_vhi_039_cell005.1, root088_m3_q7F_vhi_039_cell005.2, root088_m3_q7F_vhi_039_cell006.1, root088_m3_q7F_vhi_039_cell006.2, root088_m3_q7F_vhi_039_cell007.1, root088_m3_q7F_vhi_039_cell007.2, root088_m3_q7F_vhi_039_cell008.1, root088_m3_q7F_vhi_039_cell008.2, root088_m3_q7F_vhi_039_cell009.1, root088_m3_q7F_vhi_039_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi05R004

end
