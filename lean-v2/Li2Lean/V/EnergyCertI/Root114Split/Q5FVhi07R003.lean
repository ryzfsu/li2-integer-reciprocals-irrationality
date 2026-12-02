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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi07R003

open IK

private theorem root088_m3_q5F_vhi_052_cell000 :
    qlt (2461, 2560) (1231, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2461, 2560) (1231, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell001 :
    qlt (1231, 1280) (2463, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1231, 1280) (2463, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell002 :
    qlt (2463, 2560) (77, 80) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2463, 2560) (77, 80)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell003 :
    qlt (77, 80) (493, 512) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (77, 80) (493, 512)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell004 :
    qlt (493, 512) (1233, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (493, 512) (1233, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell005 :
    qlt (1233, 1280) (2467, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1233, 1280) (2467, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell006 :
    qlt (2467, 2560) (617, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2467, 2560) (617, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell007 :
    qlt (617, 640) (2469, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (617, 640) (2469, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell008 :
    qlt (2469, 2560) (247, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2469, 2560) (247, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_052_cell009 :
    qlt (247, 256) (2471, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (247, 256) (2471, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2461, 2560), (1231, 1280), (2463, 2560), (77, 80),
  (493, 512), (1233, 1280), (2467, 2560), (617, 640),
  (2469, 2560), (247, 256), (2471, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_052_cell000.1, root088_m3_q5F_vhi_052_cell000.2, root088_m3_q5F_vhi_052_cell001.1, root088_m3_q5F_vhi_052_cell001.2, root088_m3_q5F_vhi_052_cell002.1, root088_m3_q5F_vhi_052_cell002.2, root088_m3_q5F_vhi_052_cell003.1, root088_m3_q5F_vhi_052_cell003.2, root088_m3_q5F_vhi_052_cell004.1, root088_m3_q5F_vhi_052_cell004.2, root088_m3_q5F_vhi_052_cell005.1, root088_m3_q5F_vhi_052_cell005.2, root088_m3_q5F_vhi_052_cell006.1, root088_m3_q5F_vhi_052_cell006.2, root088_m3_q5F_vhi_052_cell007.1, root088_m3_q5F_vhi_052_cell007.2, root088_m3_q5F_vhi_052_cell008.1, root088_m3_q5F_vhi_052_cell008.2, root088_m3_q5F_vhi_052_cell009.1, root088_m3_q5F_vhi_052_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi07R003

end
