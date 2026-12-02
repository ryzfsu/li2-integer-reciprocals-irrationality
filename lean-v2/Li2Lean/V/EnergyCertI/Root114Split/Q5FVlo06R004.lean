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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo06R004

open IK

private theorem root088_m3_q5F_vlo_046_cell000 :
    qlt (47, 128) (47149, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (47, 128) (47149, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell001 :
    qlt (47149, 128000) (23649, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (47149, 128000) (23649, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell002 :
    qlt (23649, 64000) (47447, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (23649, 64000) (47447, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell003 :
    qlt (47447, 128000) (11899, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (47447, 128000) (11899, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell004 :
    qlt (11899, 32000) (9549, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (11899, 32000) (9549, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell005 :
    qlt (9549, 25600) (23947, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (9549, 25600) (23947, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell006 :
    qlt (23947, 64000) (48043, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (23947, 64000) (48043, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell007 :
    qlt (48043, 128000) (753, 2000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (48043, 128000) (753, 2000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell008 :
    qlt (753, 2000) (48341, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (753, 2000) (48341, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_046_cell009 :
    qlt (48341, 128000) (4849, 12800) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (48341, 128000) (4849, 12800)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (47, 128), (47149, 128000), (23649, 64000), (47447, 128000),
  (11899, 32000), (9549, 25600), (23947, 64000), (48043, 128000),
  (753, 2000), (48341, 128000), (4849, 12800)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_046_cell000.1, root088_m3_q5F_vlo_046_cell000.2, root088_m3_q5F_vlo_046_cell001.1, root088_m3_q5F_vlo_046_cell001.2, root088_m3_q5F_vlo_046_cell002.1, root088_m3_q5F_vlo_046_cell002.2, root088_m3_q5F_vlo_046_cell003.1, root088_m3_q5F_vlo_046_cell003.2, root088_m3_q5F_vlo_046_cell004.1, root088_m3_q5F_vlo_046_cell004.2, root088_m3_q5F_vlo_046_cell005.1, root088_m3_q5F_vlo_046_cell005.2, root088_m3_q5F_vlo_046_cell006.1, root088_m3_q5F_vlo_046_cell006.2, root088_m3_q5F_vlo_046_cell007.1, root088_m3_q5F_vlo_046_cell007.2, root088_m3_q5F_vlo_046_cell008.1, root088_m3_q5F_vlo_046_cell008.2, root088_m3_q5F_vlo_046_cell009.1, root088_m3_q5F_vlo_046_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo06R004

end
