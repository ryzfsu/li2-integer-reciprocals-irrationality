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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi06R006

open IK

private theorem root088_m3_q5F_vhi_048_cell000 :
    qlt (2421, 2560) (1211, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2421, 2560) (1211, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell001 :
    qlt (1211, 1280) (2423, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1211, 1280) (2423, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell002 :
    qlt (2423, 2560) (303, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2423, 2560) (303, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell003 :
    qlt (303, 320) (485, 512) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (303, 320) (485, 512)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell004 :
    qlt (485, 512) (1213, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (485, 512) (1213, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell005 :
    qlt (1213, 1280) (2427, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1213, 1280) (2427, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell006 :
    qlt (2427, 2560) (607, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2427, 2560) (607, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell007 :
    qlt (607, 640) (2429, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (607, 640) (2429, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell008 :
    qlt (2429, 2560) (243, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2429, 2560) (243, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_048_cell009 :
    qlt (243, 256) (2431, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (243, 256) (2431, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2421, 2560), (1211, 1280), (2423, 2560), (303, 320),
  (485, 512), (1213, 1280), (2427, 2560), (607, 640),
  (2429, 2560), (243, 256), (2431, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_048_cell000.1, root088_m3_q5F_vhi_048_cell000.2, root088_m3_q5F_vhi_048_cell001.1, root088_m3_q5F_vhi_048_cell001.2, root088_m3_q5F_vhi_048_cell002.1, root088_m3_q5F_vhi_048_cell002.2, root088_m3_q5F_vhi_048_cell003.1, root088_m3_q5F_vhi_048_cell003.2, root088_m3_q5F_vhi_048_cell004.1, root088_m3_q5F_vhi_048_cell004.2, root088_m3_q5F_vhi_048_cell005.1, root088_m3_q5F_vhi_048_cell005.2, root088_m3_q5F_vhi_048_cell006.1, root088_m3_q5F_vhi_048_cell006.2, root088_m3_q5F_vhi_048_cell007.1, root088_m3_q5F_vhi_048_cell007.2, root088_m3_q5F_vhi_048_cell008.1, root088_m3_q5F_vhi_048_cell008.2, root088_m3_q5F_vhi_048_cell009.1, root088_m3_q5F_vhi_048_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi06R006

end
