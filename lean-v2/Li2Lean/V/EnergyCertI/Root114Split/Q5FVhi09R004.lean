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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi09R004

open IK

private theorem root088_m3_q5F_vhi_067_cell000 :
    qlt (5117, 5120) (2047, 2048) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5117, 5120) (2047, 2048)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell001 :
    qlt (2047, 2048) (2559, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2047, 2048) (2559, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell002 :
    qlt (2559, 2560) (20473, 20480) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2559, 2560) (20473, 20480)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell003 :
    qlt (20473, 20480) (10237, 10240) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (20473, 20480) (10237, 10240)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell004 :
    qlt (10237, 10240) (4095, 4096) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (10237, 10240) (4095, 4096)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell005 :
    qlt (4095, 4096) (5119, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (4095, 4096) (5119, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell006 :
    qlt (5119, 5120) (20477, 20480) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5119, 5120) (20477, 20480)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell007 :
    qlt (20477, 20480) (10239, 10240) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (20477, 20480) (10239, 10240)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell008 :
    qlt (10239, 10240) (20479, 20480) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (10239, 10240) (20479, 20480)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_067_cell009 :
    qlt (20479, 20480) (40959, 40960) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (20479, 20480) (40959, 40960)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (5117, 5120), (2047, 2048), (2559, 2560), (20473, 20480),
  (10237, 10240), (4095, 4096), (5119, 5120), (20477, 20480),
  (10239, 10240), (20479, 20480), (40959, 40960)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_067_cell000.1, root088_m3_q5F_vhi_067_cell000.2, root088_m3_q5F_vhi_067_cell001.1, root088_m3_q5F_vhi_067_cell001.2, root088_m3_q5F_vhi_067_cell002.1, root088_m3_q5F_vhi_067_cell002.2, root088_m3_q5F_vhi_067_cell003.1, root088_m3_q5F_vhi_067_cell003.2, root088_m3_q5F_vhi_067_cell004.1, root088_m3_q5F_vhi_067_cell004.2, root088_m3_q5F_vhi_067_cell005.1, root088_m3_q5F_vhi_067_cell005.2, root088_m3_q5F_vhi_067_cell006.1, root088_m3_q5F_vhi_067_cell006.2, root088_m3_q5F_vhi_067_cell007.1, root088_m3_q5F_vhi_067_cell007.2, root088_m3_q5F_vhi_067_cell008.1, root088_m3_q5F_vhi_067_cell008.2, root088_m3_q5F_vhi_067_cell009.1, root088_m3_q5F_vhi_067_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi09R004

end
