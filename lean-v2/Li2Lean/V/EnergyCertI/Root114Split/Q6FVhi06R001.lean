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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi06R001

open IK

private theorem root088_m3_q6F_vhi_043_cell000 :
    qlt (473, 512) (1183, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (473, 512) (1183, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell001 :
    qlt (1183, 1280) (2367, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1183, 1280) (2367, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell002 :
    qlt (2367, 2560) (37, 40) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2367, 2560) (37, 40)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell003 :
    qlt (37, 40) (2369, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (37, 40) (2369, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell004 :
    qlt (2369, 2560) (237, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2369, 2560) (237, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell005 :
    qlt (237, 256) (2371, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (237, 256) (2371, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell006 :
    qlt (2371, 2560) (593, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2371, 2560) (593, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell007 :
    qlt (593, 640) (2373, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (593, 640) (2373, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell008 :
    qlt (2373, 2560) (1187, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2373, 2560) (1187, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_043_cell009 :
    qlt (1187, 1280) (475, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1187, 1280) (475, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (473, 512), (1183, 1280), (2367, 2560), (37, 40),
  (2369, 2560), (237, 256), (2371, 2560), (593, 640),
  (2373, 2560), (1187, 1280), (475, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_043_cell000.1, root088_m3_q6F_vhi_043_cell000.2, root088_m3_q6F_vhi_043_cell001.1, root088_m3_q6F_vhi_043_cell001.2, root088_m3_q6F_vhi_043_cell002.1, root088_m3_q6F_vhi_043_cell002.2, root088_m3_q6F_vhi_043_cell003.1, root088_m3_q6F_vhi_043_cell003.2, root088_m3_q6F_vhi_043_cell004.1, root088_m3_q6F_vhi_043_cell004.2, root088_m3_q6F_vhi_043_cell005.1, root088_m3_q6F_vhi_043_cell005.2, root088_m3_q6F_vhi_043_cell006.1, root088_m3_q6F_vhi_043_cell006.2, root088_m3_q6F_vhi_043_cell007.1, root088_m3_q6F_vhi_043_cell007.2, root088_m3_q6F_vhi_043_cell008.1, root088_m3_q6F_vhi_043_cell008.2, root088_m3_q6F_vhi_043_cell009.1, root088_m3_q6F_vhi_043_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi06R001

end
