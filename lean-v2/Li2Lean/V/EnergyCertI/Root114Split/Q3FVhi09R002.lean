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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi09R002

open IK

private theorem root088_m3_q3F_vhi_065_cell000 :
    qlt (10223, 10240) (20447, 20480) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (10223, 10240) (20447, 20480)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell001 :
    qlt (20447, 20480) (639, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (20447, 20480) (639, 640)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell002 :
    qlt (639, 640) (20449, 20480) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (639, 640) (20449, 20480)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell003 :
    qlt (20449, 20480) (2045, 2048) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (20449, 20480) (2045, 2048)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell004 :
    qlt (2045, 2048) (20451, 20480) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (2045, 2048) (20451, 20480)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell005 :
    qlt (20451, 20480) (5113, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (20451, 20480) (5113, 5120)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell006 :
    qlt (5113, 5120) (20453, 20480) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (5113, 5120) (20453, 20480)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell007 :
    qlt (20453, 20480) (10227, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (20453, 20480) (10227, 10240)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell008 :
    qlt (10227, 10240) (4091, 4096) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (10227, 10240) (4091, 4096)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vhi_065_cell009 :
    qlt (4091, 4096) (2557, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vhi) (4091, 4096) (2557, 2560)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vhi) (kvQ 3) [
  (10223, 10240), (20447, 20480), (639, 640), (20449, 20480),
  (2045, 2048), (20451, 20480), (5113, 5120), (20453, 20480),
  (10227, 10240), (4091, 4096), (2557, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_vhi_065_cell000.1, root088_m3_q3F_vhi_065_cell000.2, root088_m3_q3F_vhi_065_cell001.1, root088_m3_q3F_vhi_065_cell001.2, root088_m3_q3F_vhi_065_cell002.1, root088_m3_q3F_vhi_065_cell002.2, root088_m3_q3F_vhi_065_cell003.1, root088_m3_q3F_vhi_065_cell003.2, root088_m3_q3F_vhi_065_cell004.1, root088_m3_q3F_vhi_065_cell004.2, root088_m3_q3F_vhi_065_cell005.1, root088_m3_q3F_vhi_065_cell005.2, root088_m3_q3F_vhi_065_cell006.1, root088_m3_q3F_vhi_065_cell006.2, root088_m3_q3F_vhi_065_cell007.1, root088_m3_q3F_vhi_065_cell007.2, root088_m3_q3F_vhi_065_cell008.1, root088_m3_q3F_vhi_065_cell008.2, root088_m3_q3F_vhi_065_cell009.1, root088_m3_q3F_vhi_065_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVhi09R002

end
