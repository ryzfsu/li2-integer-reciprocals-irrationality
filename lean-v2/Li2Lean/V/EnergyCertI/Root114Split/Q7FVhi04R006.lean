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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi04R006

open IK

private theorem root088_m3_q7F_vhi_034_cell000 :
    qlt (277, 320) (1109, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (277, 320) (1109, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell001 :
    qlt (1109, 1280) (111, 128) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1109, 1280) (111, 128)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell002 :
    qlt (111, 128) (1111, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (111, 128) (1111, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell003 :
    qlt (1111, 1280) (139, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1111, 1280) (139, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell004 :
    qlt (139, 160) (1113, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (139, 160) (1113, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell005 :
    qlt (1113, 1280) (557, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1113, 1280) (557, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell006 :
    qlt (557, 640) (223, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (557, 640) (223, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell007 :
    qlt (223, 256) (279, 320) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (223, 256) (279, 320)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell008 :
    qlt (279, 320) (1117, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (279, 320) (1117, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_034_cell009 :
    qlt (1117, 1280) (559, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1117, 1280) (559, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (277, 320), (1109, 1280), (111, 128), (1111, 1280),
  (139, 160), (1113, 1280), (557, 640), (223, 256),
  (279, 320), (1117, 1280), (559, 640)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_034_cell000.1, root088_m3_q7F_vhi_034_cell000.2, root088_m3_q7F_vhi_034_cell001.1, root088_m3_q7F_vhi_034_cell001.2, root088_m3_q7F_vhi_034_cell002.1, root088_m3_q7F_vhi_034_cell002.2, root088_m3_q7F_vhi_034_cell003.1, root088_m3_q7F_vhi_034_cell003.2, root088_m3_q7F_vhi_034_cell004.1, root088_m3_q7F_vhi_034_cell004.2, root088_m3_q7F_vhi_034_cell005.1, root088_m3_q7F_vhi_034_cell005.2, root088_m3_q7F_vhi_034_cell006.1, root088_m3_q7F_vhi_034_cell006.2, root088_m3_q7F_vhi_034_cell007.1, root088_m3_q7F_vhi_034_cell007.2, root088_m3_q7F_vhi_034_cell008.1, root088_m3_q7F_vhi_034_cell008.2, root088_m3_q7F_vhi_034_cell009.1, root088_m3_q7F_vhi_034_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi04R006

end
