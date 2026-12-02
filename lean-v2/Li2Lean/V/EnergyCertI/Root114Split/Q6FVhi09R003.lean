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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi09R003

open IK

private theorem root088_m3_q6F_vhi_066_cell000 :
    qlt (511, 512) (10221, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (511, 512) (10221, 10240)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell001 :
    qlt (10221, 10240) (5111, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (10221, 10240) (5111, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell002 :
    qlt (5111, 5120) (10223, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (5111, 5120) (10223, 10240)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell003 :
    qlt (10223, 10240) (20447, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (10223, 10240) (20447, 20480)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell004 :
    qlt (20447, 20480) (639, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (20447, 20480) (639, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell005 :
    qlt (639, 640) (20449, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (639, 640) (20449, 20480)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell006 :
    qlt (20449, 20480) (2045, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (20449, 20480) (2045, 2048)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell007 :
    qlt (2045, 2048) (20451, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2045, 2048) (20451, 20480)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell008 :
    qlt (20451, 20480) (5113, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (20451, 20480) (5113, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_066_cell009 :
    qlt (5113, 5120) (20453, 20480) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (5113, 5120) (20453, 20480)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (511, 512), (10221, 10240), (5111, 5120), (10223, 10240),
  (20447, 20480), (639, 640), (20449, 20480), (2045, 2048),
  (20451, 20480), (5113, 5120), (20453, 20480)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_066_cell000.1, root088_m3_q6F_vhi_066_cell000.2, root088_m3_q6F_vhi_066_cell001.1, root088_m3_q6F_vhi_066_cell001.2, root088_m3_q6F_vhi_066_cell002.1, root088_m3_q6F_vhi_066_cell002.2, root088_m3_q6F_vhi_066_cell003.1, root088_m3_q6F_vhi_066_cell003.2, root088_m3_q6F_vhi_066_cell004.1, root088_m3_q6F_vhi_066_cell004.2, root088_m3_q6F_vhi_066_cell005.1, root088_m3_q6F_vhi_066_cell005.2, root088_m3_q6F_vhi_066_cell006.1, root088_m3_q6F_vhi_066_cell006.2, root088_m3_q6F_vhi_066_cell007.1, root088_m3_q6F_vhi_066_cell007.2, root088_m3_q6F_vhi_066_cell008.1, root088_m3_q6F_vhi_066_cell008.2, root088_m3_q6F_vhi_066_cell009.1, root088_m3_q6F_vhi_066_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi09R003

end
