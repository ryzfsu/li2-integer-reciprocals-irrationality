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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R005

open IK

private theorem root088_m3_q5F_vhi_040_cell000 :
    qlt (2333, 2560) (1167, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2333, 2560) (1167, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell001 :
    qlt (1167, 1280) (467, 512) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1167, 1280) (467, 512)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell002 :
    qlt (467, 512) (73, 80) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (467, 512) (73, 80)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell003 :
    qlt (73, 80) (2337, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (73, 80) (2337, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell004 :
    qlt (2337, 2560) (1169, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2337, 2560) (1169, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell005 :
    qlt (1169, 1280) (2339, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1169, 1280) (2339, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell006 :
    qlt (2339, 2560) (117, 128) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2339, 2560) (117, 128)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell007 :
    qlt (117, 128) (2341, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (117, 128) (2341, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell008 :
    qlt (2341, 2560) (1171, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2341, 2560) (1171, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_040_cell009 :
    qlt (1171, 1280) (2343, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1171, 1280) (2343, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2333, 2560), (1167, 1280), (467, 512), (73, 80),
  (2337, 2560), (1169, 1280), (2339, 2560), (117, 128),
  (2341, 2560), (1171, 1280), (2343, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_040_cell000.1, root088_m3_q5F_vhi_040_cell000.2, root088_m3_q5F_vhi_040_cell001.1, root088_m3_q5F_vhi_040_cell001.2, root088_m3_q5F_vhi_040_cell002.1, root088_m3_q5F_vhi_040_cell002.2, root088_m3_q5F_vhi_040_cell003.1, root088_m3_q5F_vhi_040_cell003.2, root088_m3_q5F_vhi_040_cell004.1, root088_m3_q5F_vhi_040_cell004.2, root088_m3_q5F_vhi_040_cell005.1, root088_m3_q5F_vhi_040_cell005.2, root088_m3_q5F_vhi_040_cell006.1, root088_m3_q5F_vhi_040_cell006.2, root088_m3_q5F_vhi_040_cell007.1, root088_m3_q5F_vhi_040_cell007.2, root088_m3_q5F_vhi_040_cell008.1, root088_m3_q5F_vhi_040_cell008.2, root088_m3_q5F_vhi_040_cell009.1, root088_m3_q5F_vhi_040_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi05R005

end
