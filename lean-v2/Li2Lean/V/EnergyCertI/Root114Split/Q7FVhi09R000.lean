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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R000

open IK

private theorem root088_m3_q7F_vhi_063_cell000 :
    qlt (5091, 5120) (1273, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5091, 5120) (1273, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell001 :
    qlt (1273, 1280) (5093, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1273, 1280) (5093, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell002 :
    qlt (5093, 5120) (2547, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5093, 5120) (2547, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell003 :
    qlt (2547, 2560) (1019, 1024) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2547, 2560) (1019, 1024)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell004 :
    qlt (1019, 1024) (637, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1019, 1024) (637, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell005 :
    qlt (637, 640) (5097, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (637, 640) (5097, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell006 :
    qlt (5097, 5120) (2549, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5097, 5120) (2549, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell007 :
    qlt (2549, 2560) (5099, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2549, 2560) (5099, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell008 :
    qlt (5099, 5120) (255, 256) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (5099, 5120) (255, 256)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_063_cell009 :
    qlt (255, 256) (5101, 5120) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (255, 256) (5101, 5120)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (5091, 5120), (1273, 1280), (5093, 5120), (2547, 2560),
  (1019, 1024), (637, 640), (5097, 5120), (2549, 2560),
  (5099, 5120), (255, 256), (5101, 5120)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_063_cell000.1, root088_m3_q7F_vhi_063_cell000.2, root088_m3_q7F_vhi_063_cell001.1, root088_m3_q7F_vhi_063_cell001.2, root088_m3_q7F_vhi_063_cell002.1, root088_m3_q7F_vhi_063_cell002.2, root088_m3_q7F_vhi_063_cell003.1, root088_m3_q7F_vhi_063_cell003.2, root088_m3_q7F_vhi_063_cell004.1, root088_m3_q7F_vhi_063_cell004.2, root088_m3_q7F_vhi_063_cell005.1, root088_m3_q7F_vhi_063_cell005.2, root088_m3_q7F_vhi_063_cell006.1, root088_m3_q7F_vhi_063_cell006.2, root088_m3_q7F_vhi_063_cell007.1, root088_m3_q7F_vhi_063_cell007.2, root088_m3_q7F_vhi_063_cell008.1, root088_m3_q7F_vhi_063_cell008.2, root088_m3_q7F_vhi_063_cell009.1, root088_m3_q7F_vhi_063_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi09R000

end
