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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi06R005

open IK

private theorem root088_m3_q7F_vhi_047_cell000 :
    qlt (241, 256) (2411, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (241, 256) (2411, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell001 :
    qlt (2411, 2560) (603, 640) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2411, 2560) (603, 640)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell002 :
    qlt (603, 640) (2413, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (603, 640) (2413, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell003 :
    qlt (2413, 2560) (1207, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2413, 2560) (1207, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell004 :
    qlt (1207, 1280) (483, 512) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1207, 1280) (483, 512)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell005 :
    qlt (483, 512) (151, 160) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (483, 512) (151, 160)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell006 :
    qlt (151, 160) (2417, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (151, 160) (2417, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell007 :
    qlt (2417, 2560) (1209, 1280) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2417, 2560) (1209, 1280)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell008 :
    qlt (1209, 1280) (2419, 2560) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (1209, 1280) (2419, 2560)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vhi_047_cell009 :
    qlt (2419, 2560) (121, 128) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vhi) (2419, 2560) (121, 128)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vhi) (kvQ 7) [
  (241, 256), (2411, 2560), (603, 640), (2413, 2560),
  (1207, 1280), (483, 512), (151, 160), (2417, 2560),
  (1209, 1280), (2419, 2560), (121, 128)] = true := by
  simp only [cellsOK, root088_m3_q7F_vhi_047_cell000.1, root088_m3_q7F_vhi_047_cell000.2, root088_m3_q7F_vhi_047_cell001.1, root088_m3_q7F_vhi_047_cell001.2, root088_m3_q7F_vhi_047_cell002.1, root088_m3_q7F_vhi_047_cell002.2, root088_m3_q7F_vhi_047_cell003.1, root088_m3_q7F_vhi_047_cell003.2, root088_m3_q7F_vhi_047_cell004.1, root088_m3_q7F_vhi_047_cell004.2, root088_m3_q7F_vhi_047_cell005.1, root088_m3_q7F_vhi_047_cell005.2, root088_m3_q7F_vhi_047_cell006.1, root088_m3_q7F_vhi_047_cell006.2, root088_m3_q7F_vhi_047_cell007.1, root088_m3_q7F_vhi_047_cell007.2, root088_m3_q7F_vhi_047_cell008.1, root088_m3_q7F_vhi_047_cell008.2, root088_m3_q7F_vhi_047_cell009.1, root088_m3_q7F_vhi_047_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVhi06R005

end
