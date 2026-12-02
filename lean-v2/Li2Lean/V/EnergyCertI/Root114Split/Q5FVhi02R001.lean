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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi02R001

open IK

private theorem root088_m3_q5F_vhi_015_cell000 :
    qlt (459, 640) (919, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (459, 640) (919, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell001 :
    qlt (919, 1280) (23, 32) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (919, 1280) (23, 32)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell002 :
    qlt (23, 32) (921, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (23, 32) (921, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell003 :
    qlt (921, 1280) (461, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (921, 1280) (461, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell004 :
    qlt (461, 640) (923, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (461, 640) (923, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell005 :
    qlt (923, 1280) (231, 320) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (923, 1280) (231, 320)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell006 :
    qlt (231, 320) (185, 256) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (231, 320) (185, 256)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell007 :
    qlt (185, 256) (463, 640) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (185, 256) (463, 640)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell008 :
    qlt (463, 640) (927, 1280) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (463, 640) (927, 1280)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vhi_015_cell009 :
    qlt (927, 1280) (29, 40) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vhi) (927, 1280) (29, 40)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vhi) (kvQ 5) [
  (459, 640), (919, 1280), (23, 32), (921, 1280),
  (461, 640), (923, 1280), (231, 320), (185, 256),
  (463, 640), (927, 1280), (29, 40)] = true := by
  simp only [cellsOK, root088_m3_q5F_vhi_015_cell000.1, root088_m3_q5F_vhi_015_cell000.2, root088_m3_q5F_vhi_015_cell001.1, root088_m3_q5F_vhi_015_cell001.2, root088_m3_q5F_vhi_015_cell002.1, root088_m3_q5F_vhi_015_cell002.2, root088_m3_q5F_vhi_015_cell003.1, root088_m3_q5F_vhi_015_cell003.2, root088_m3_q5F_vhi_015_cell004.1, root088_m3_q5F_vhi_015_cell004.2, root088_m3_q5F_vhi_015_cell005.1, root088_m3_q5F_vhi_015_cell005.2, root088_m3_q5F_vhi_015_cell006.1, root088_m3_q5F_vhi_015_cell006.2, root088_m3_q5F_vhi_015_cell007.1, root088_m3_q5F_vhi_015_cell007.2, root088_m3_q5F_vhi_015_cell008.1, root088_m3_q5F_vhi_015_cell008.2, root088_m3_q5F_vhi_015_cell009.1, root088_m3_q5F_vhi_015_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVhi02R001

end
