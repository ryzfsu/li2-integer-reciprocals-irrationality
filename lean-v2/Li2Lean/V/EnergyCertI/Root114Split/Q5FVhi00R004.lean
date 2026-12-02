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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi00R004

open IK

private theorem root088_m3_q5F_vhi_004_cell000 :
    qlt (101, 160) (809, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (101, 160) (809, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell001 :
    qlt (809, 1280) (81, 128) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (809, 1280) (81, 128)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell002 :
    qlt (81, 128) (811, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (81, 128) (811, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell003 :
    qlt (811, 1280) (203, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (811, 1280) (203, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell004 :
    qlt (203, 320) (813, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (203, 320) (813, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell005 :
    qlt (813, 1280) (407, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (813, 1280) (407, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell006 :
    qlt (407, 640) (163, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (407, 640) (163, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell007 :
    qlt (163, 256) (51, 80) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (163, 256) (51, 80)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell008 :
    qlt (51, 80) (817, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (51, 80) (817, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_004_cell009 :
    qlt (817, 1280) (409, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (817, 1280) (409, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (101, 160), (809, 1280), (81, 128), (811, 1280),
  (203, 320), (813, 1280), (407, 640), (163, 256),
  (51, 80), (817, 1280), (409, 640)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_004_cell000.1, root088_m3_q5F_vhi_004_cell000.2, root088_m3_q5F_vhi_004_cell001.1, root088_m3_q5F_vhi_004_cell001.2, root088_m3_q5F_vhi_004_cell002.1, root088_m3_q5F_vhi_004_cell002.2, root088_m3_q5F_vhi_004_cell003.1, root088_m3_q5F_vhi_004_cell003.2, root088_m3_q5F_vhi_004_cell004.1, root088_m3_q5F_vhi_004_cell004.2, root088_m3_q5F_vhi_004_cell005.1, root088_m3_q5F_vhi_004_cell005.2, root088_m3_q5F_vhi_004_cell006.1, root088_m3_q5F_vhi_004_cell006.2, root088_m3_q5F_vhi_004_cell007.1, root088_m3_q5F_vhi_004_cell007.2, root088_m3_q5F_vhi_004_cell008.1, root088_m3_q5F_vhi_004_cell008.2, root088_m3_q5F_vhi_004_cell009.1, root088_m3_q5F_vhi_004_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi00R004

end
