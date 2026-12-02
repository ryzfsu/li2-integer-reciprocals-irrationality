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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi08R003

open IK

private theorem root088_m3_q5F_vhi_059_cell000 :
    qlt (1263, 1280) (5053, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1263, 1280) (5053, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell001 :
    qlt (5053, 5120) (2527, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5053, 5120) (2527, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell002 :
    qlt (2527, 2560) (1011, 1024) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2527, 2560) (1011, 1024)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell003 :
    qlt (1011, 1024) (79, 80) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1011, 1024) (79, 80)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell004 :
    qlt (79, 80) (5057, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (79, 80) (5057, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell005 :
    qlt (5057, 5120) (2529, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5057, 5120) (2529, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell006 :
    qlt (2529, 2560) (5059, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2529, 2560) (5059, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell007 :
    qlt (5059, 5120) (253, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5059, 5120) (253, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell008 :
    qlt (253, 256) (5061, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (253, 256) (5061, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_059_cell009 :
    qlt (5061, 5120) (2531, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5061, 5120) (2531, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (1263, 1280), (5053, 5120), (2527, 2560), (1011, 1024),
  (79, 80), (5057, 5120), (2529, 2560), (5059, 5120),
  (253, 256), (5061, 5120), (2531, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_059_cell000.1, root088_m3_q5F_vhi_059_cell000.2, root088_m3_q5F_vhi_059_cell001.1, root088_m3_q5F_vhi_059_cell001.2, root088_m3_q5F_vhi_059_cell002.1, root088_m3_q5F_vhi_059_cell002.2, root088_m3_q5F_vhi_059_cell003.1, root088_m3_q5F_vhi_059_cell003.2, root088_m3_q5F_vhi_059_cell004.1, root088_m3_q5F_vhi_059_cell004.2, root088_m3_q5F_vhi_059_cell005.1, root088_m3_q5F_vhi_059_cell005.2, root088_m3_q5F_vhi_059_cell006.1, root088_m3_q5F_vhi_059_cell006.2, root088_m3_q5F_vhi_059_cell007.1, root088_m3_q5F_vhi_059_cell007.2, root088_m3_q5F_vhi_059_cell008.1, root088_m3_q5F_vhi_059_cell008.2, root088_m3_q5F_vhi_059_cell009.1, root088_m3_q5F_vhi_059_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi08R003

end
