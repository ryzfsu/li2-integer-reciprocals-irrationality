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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi07R003

open IK

private theorem root088_m3_q6F_vhi_052_cell000 :
    qlt (491, 512) (307, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (491, 512) (307, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell001 :
    qlt (307, 320) (2457, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (307, 320) (2457, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell002 :
    qlt (2457, 2560) (1229, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2457, 2560) (1229, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell003 :
    qlt (1229, 1280) (2459, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1229, 1280) (2459, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell004 :
    qlt (2459, 2560) (123, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2459, 2560) (123, 128)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell005 :
    qlt (123, 128) (2461, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (123, 128) (2461, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell006 :
    qlt (2461, 2560) (1231, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2461, 2560) (1231, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell007 :
    qlt (1231, 1280) (2463, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1231, 1280) (2463, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell008 :
    qlt (2463, 2560) (77, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2463, 2560) (77, 80)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_052_cell009 :
    qlt (77, 80) (493, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (77, 80) (493, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (491, 512), (307, 320), (2457, 2560), (1229, 1280),
  (2459, 2560), (123, 128), (2461, 2560), (1231, 1280),
  (2463, 2560), (77, 80), (493, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_052_cell000.1, root088_m3_q6F_vhi_052_cell000.2, root088_m3_q6F_vhi_052_cell001.1, root088_m3_q6F_vhi_052_cell001.2, root088_m3_q6F_vhi_052_cell002.1, root088_m3_q6F_vhi_052_cell002.2, root088_m3_q6F_vhi_052_cell003.1, root088_m3_q6F_vhi_052_cell003.2, root088_m3_q6F_vhi_052_cell004.1, root088_m3_q6F_vhi_052_cell004.2, root088_m3_q6F_vhi_052_cell005.1, root088_m3_q6F_vhi_052_cell005.2, root088_m3_q6F_vhi_052_cell006.1, root088_m3_q6F_vhi_052_cell006.2, root088_m3_q6F_vhi_052_cell007.1, root088_m3_q6F_vhi_052_cell007.2, root088_m3_q6F_vhi_052_cell008.1, root088_m3_q6F_vhi_052_cell008.2, root088_m3_q6F_vhi_052_cell009.1, root088_m3_q6F_vhi_052_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi07R003

end
