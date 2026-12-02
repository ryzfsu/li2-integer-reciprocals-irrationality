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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R004

open IK

private theorem root088_m3_q6F_vlo_032_cell000 :
    qlt (25097, 128000) (12623, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25097, 128000) (12623, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell001 :
    qlt (12623, 64000) (5079, 25600) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12623, 64000) (5079, 25600)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell002 :
    qlt (5079, 25600) (3193, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (5079, 25600) (3193, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell003 :
    qlt (3193, 16000) (25693, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (3193, 16000) (25693, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell004 :
    qlt (25693, 128000) (12921, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25693, 128000) (12921, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell005 :
    qlt (12921, 64000) (25991, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (12921, 64000) (25991, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell006 :
    qlt (25991, 128000) (1307, 6400) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (25991, 128000) (1307, 6400)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell007 :
    qlt (1307, 6400) (26289, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1307, 6400) (26289, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell008 :
    qlt (26289, 128000) (13219, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (26289, 128000) (13219, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_032_cell009 :
    qlt (13219, 64000) (26587, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13219, 64000) (26587, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (25097, 128000), (12623, 64000), (5079, 25600), (3193, 16000),
  (25693, 128000), (12921, 64000), (25991, 128000), (1307, 6400),
  (26289, 128000), (13219, 64000), (26587, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_032_cell000.1, root088_m3_q6F_vlo_032_cell000.2, root088_m3_q6F_vlo_032_cell001.1, root088_m3_q6F_vlo_032_cell001.2, root088_m3_q6F_vlo_032_cell002.1, root088_m3_q6F_vlo_032_cell002.2, root088_m3_q6F_vlo_032_cell003.1, root088_m3_q6F_vlo_032_cell003.2, root088_m3_q6F_vlo_032_cell004.1, root088_m3_q6F_vlo_032_cell004.2, root088_m3_q6F_vlo_032_cell005.1, root088_m3_q6F_vlo_032_cell005.2, root088_m3_q6F_vlo_032_cell006.1, root088_m3_q6F_vlo_032_cell006.2, root088_m3_q6F_vlo_032_cell007.1, root088_m3_q6F_vlo_032_cell007.2, root088_m3_q6F_vlo_032_cell008.1, root088_m3_q6F_vlo_032_cell008.2, root088_m3_q6F_vlo_032_cell009.1, root088_m3_q6F_vlo_032_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R004

end
