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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi06R005

open IK

private theorem root088_m3_q6F_vhi_047_cell000 :
    qlt (481, 512) (1203, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (481, 512) (1203, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell001 :
    qlt (1203, 1280) (2407, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1203, 1280) (2407, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell002 :
    qlt (2407, 2560) (301, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2407, 2560) (301, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell003 :
    qlt (301, 320) (2409, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (301, 320) (2409, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell004 :
    qlt (2409, 2560) (241, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2409, 2560) (241, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell005 :
    qlt (241, 256) (2411, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (241, 256) (2411, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell006 :
    qlt (2411, 2560) (603, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2411, 2560) (603, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell007 :
    qlt (603, 640) (2413, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (603, 640) (2413, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell008 :
    qlt (2413, 2560) (1207, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2413, 2560) (1207, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_047_cell009 :
    qlt (1207, 1280) (483, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1207, 1280) (483, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (481, 512), (1203, 1280), (2407, 2560), (301, 320),
  (2409, 2560), (241, 256), (2411, 2560), (603, 640),
  (2413, 2560), (1207, 1280), (483, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_047_cell000.1, root088_m3_q6F_vhi_047_cell000.2, root088_m3_q6F_vhi_047_cell001.1, root088_m3_q6F_vhi_047_cell001.2, root088_m3_q6F_vhi_047_cell002.1, root088_m3_q6F_vhi_047_cell002.2, root088_m3_q6F_vhi_047_cell003.1, root088_m3_q6F_vhi_047_cell003.2, root088_m3_q6F_vhi_047_cell004.1, root088_m3_q6F_vhi_047_cell004.2, root088_m3_q6F_vhi_047_cell005.1, root088_m3_q6F_vhi_047_cell005.2, root088_m3_q6F_vhi_047_cell006.1, root088_m3_q6F_vhi_047_cell006.2, root088_m3_q6F_vhi_047_cell007.1, root088_m3_q6F_vhi_047_cell007.2, root088_m3_q6F_vhi_047_cell008.1, root088_m3_q6F_vhi_047_cell008.2, root088_m3_q6F_vhi_047_cell009.1, root088_m3_q6F_vhi_047_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi06R005

end
