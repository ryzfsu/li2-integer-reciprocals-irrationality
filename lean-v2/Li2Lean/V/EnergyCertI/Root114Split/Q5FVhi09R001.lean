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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi09R001

open IK

private theorem root088_m3_q5F_vhi_064_cell000 :
    qlt (2551, 2560) (5103, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2551, 2560) (5103, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell001 :
    qlt (5103, 5120) (319, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5103, 5120) (319, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell002 :
    qlt (319, 320) (1021, 1024) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (319, 320) (1021, 1024)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell003 :
    qlt (1021, 1024) (2553, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1021, 1024) (2553, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell004 :
    qlt (2553, 2560) (5107, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2553, 2560) (5107, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell005 :
    qlt (5107, 5120) (2043, 2048) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5107, 5120) (2043, 2048)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell006 :
    qlt (2043, 2048) (1277, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (2043, 2048) (1277, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell007 :
    qlt (1277, 1280) (10217, 10240) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (1277, 1280) (10217, 10240)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell008 :
    qlt (10217, 10240) (5109, 5120) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (10217, 10240) (5109, 5120)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_064_cell009 :
    qlt (5109, 5120) (10219, 10240) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (5109, 5120) (10219, 10240)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (2551, 2560), (5103, 5120), (319, 320), (1021, 1024),
  (2553, 2560), (5107, 5120), (2043, 2048), (1277, 1280),
  (10217, 10240), (5109, 5120), (10219, 10240)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_064_cell000.1, root088_m3_q5F_vhi_064_cell000.2, root088_m3_q5F_vhi_064_cell001.1, root088_m3_q5F_vhi_064_cell001.2, root088_m3_q5F_vhi_064_cell002.1, root088_m3_q5F_vhi_064_cell002.2, root088_m3_q5F_vhi_064_cell003.1, root088_m3_q5F_vhi_064_cell003.2, root088_m3_q5F_vhi_064_cell004.1, root088_m3_q5F_vhi_064_cell004.2, root088_m3_q5F_vhi_064_cell005.1, root088_m3_q5F_vhi_064_cell005.2, root088_m3_q5F_vhi_064_cell006.1, root088_m3_q5F_vhi_064_cell006.2, root088_m3_q5F_vhi_064_cell007.1, root088_m3_q5F_vhi_064_cell007.2, root088_m3_q5F_vhi_064_cell008.1, root088_m3_q5F_vhi_064_cell008.2, root088_m3_q5F_vhi_064_cell009.1, root088_m3_q5F_vhi_064_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi09R001

end
