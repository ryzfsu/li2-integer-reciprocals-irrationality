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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi08R001

open IK

private theorem root088_m3_q5F_vhi_057_cell000 :
    qlt (2511, 2560) (5023, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2511, 2560) (5023, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell001 :
    qlt (5023, 5120) (157, 160) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5023, 5120) (157, 160)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell002 :
    qlt (157, 160) (1005, 1024) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (157, 160) (1005, 1024)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell003 :
    qlt (1005, 1024) (2513, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1005, 1024) (2513, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell004 :
    qlt (2513, 2560) (5027, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2513, 2560) (5027, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell005 :
    qlt (5027, 5120) (1257, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5027, 5120) (1257, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell006 :
    qlt (1257, 1280) (5029, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1257, 1280) (5029, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell007 :
    qlt (5029, 5120) (503, 512) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5029, 5120) (503, 512)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell008 :
    qlt (503, 512) (629, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (503, 512) (629, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_057_cell009 :
    qlt (629, 640) (2517, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (629, 640) (2517, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2511, 2560), (5023, 5120), (157, 160), (1005, 1024),
  (2513, 2560), (5027, 5120), (1257, 1280), (5029, 5120),
  (503, 512), (629, 640), (2517, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_057_cell000.1, root088_m3_q5F_vhi_057_cell000.2, root088_m3_q5F_vhi_057_cell001.1, root088_m3_q5F_vhi_057_cell001.2, root088_m3_q5F_vhi_057_cell002.1, root088_m3_q5F_vhi_057_cell002.2, root088_m3_q5F_vhi_057_cell003.1, root088_m3_q5F_vhi_057_cell003.2, root088_m3_q5F_vhi_057_cell004.1, root088_m3_q5F_vhi_057_cell004.2, root088_m3_q5F_vhi_057_cell005.1, root088_m3_q5F_vhi_057_cell005.2, root088_m3_q5F_vhi_057_cell006.1, root088_m3_q5F_vhi_057_cell006.2, root088_m3_q5F_vhi_057_cell007.1, root088_m3_q5F_vhi_057_cell007.2, root088_m3_q5F_vhi_057_cell008.1, root088_m3_q5F_vhi_057_cell008.2, root088_m3_q5F_vhi_057_cell009.1, root088_m3_q5F_vhi_057_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi08R001

end
