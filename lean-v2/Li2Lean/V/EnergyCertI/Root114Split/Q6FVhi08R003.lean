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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi08R003

open IK

private theorem root088_m3_q6F_vhi_059_cell000 :
    qlt (2519, 2560) (63, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2519, 2560) (63, 64)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell001 :
    qlt (63, 64) (2521, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (63, 64) (2521, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell002 :
    qlt (2521, 2560) (1261, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2521, 2560) (1261, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell003 :
    qlt (1261, 1280) (2523, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1261, 1280) (2523, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell004 :
    qlt (2523, 2560) (631, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2523, 2560) (631, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell005 :
    qlt (631, 640) (5049, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (631, 640) (5049, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell006 :
    qlt (5049, 5120) (505, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (5049, 5120) (505, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell007 :
    qlt (505, 512) (5051, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (505, 512) (5051, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell008 :
    qlt (5051, 5120) (1263, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (5051, 5120) (1263, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_059_cell009 :
    qlt (1263, 1280) (5053, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1263, 1280) (5053, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (2519, 2560), (63, 64), (2521, 2560), (1261, 1280),
  (2523, 2560), (631, 640), (5049, 5120), (505, 512),
  (5051, 5120), (1263, 1280), (5053, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_059_cell000.1, root088_m3_q6F_vhi_059_cell000.2, root088_m3_q6F_vhi_059_cell001.1, root088_m3_q6F_vhi_059_cell001.2, root088_m3_q6F_vhi_059_cell002.1, root088_m3_q6F_vhi_059_cell002.2, root088_m3_q6F_vhi_059_cell003.1, root088_m3_q6F_vhi_059_cell003.2, root088_m3_q6F_vhi_059_cell004.1, root088_m3_q6F_vhi_059_cell004.2, root088_m3_q6F_vhi_059_cell005.1, root088_m3_q6F_vhi_059_cell005.2, root088_m3_q6F_vhi_059_cell006.1, root088_m3_q6F_vhi_059_cell006.2, root088_m3_q6F_vhi_059_cell007.1, root088_m3_q6F_vhi_059_cell007.2, root088_m3_q6F_vhi_059_cell008.1, root088_m3_q6F_vhi_059_cell008.2, root088_m3_q6F_vhi_059_cell009.1, root088_m3_q6F_vhi_059_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi08R003

end
