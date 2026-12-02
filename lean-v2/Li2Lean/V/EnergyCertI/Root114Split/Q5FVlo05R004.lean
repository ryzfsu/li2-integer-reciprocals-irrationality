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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo05R004

open IK

private theorem root088_m3_q5F_vlo_039_cell000 :
    qlt (3657, 12800) (36719, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (3657, 12800) (36719, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell001 :
    qlt (36719, 128000) (9217, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (36719, 128000) (9217, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell002 :
    qlt (9217, 32000) (37017, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (9217, 32000) (37017, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell003 :
    qlt (37017, 128000) (18583, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (37017, 128000) (18583, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell004 :
    qlt (18583, 64000) (7463, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (18583, 64000) (7463, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell005 :
    qlt (7463, 25600) (4683, 16000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (7463, 25600) (4683, 16000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell006 :
    qlt (4683, 16000) (37613, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (4683, 16000) (37613, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell007 :
    qlt (37613, 128000) (18881, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (37613, 128000) (18881, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell008 :
    qlt (18881, 64000) (37911, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (18881, 64000) (37911, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_039_cell009 :
    qlt (37911, 128000) (1903, 6400) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (37911, 128000) (1903, 6400)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (3657, 12800), (36719, 128000), (9217, 32000), (37017, 128000),
  (18583, 64000), (7463, 25600), (4683, 16000), (37613, 128000),
  (18881, 64000), (37911, 128000), (1903, 6400)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_039_cell000.1, root088_m3_q5F_vlo_039_cell000.2, root088_m3_q5F_vlo_039_cell001.1, root088_m3_q5F_vlo_039_cell001.2, root088_m3_q5F_vlo_039_cell002.1, root088_m3_q5F_vlo_039_cell002.2, root088_m3_q5F_vlo_039_cell003.1, root088_m3_q5F_vlo_039_cell003.2, root088_m3_q5F_vlo_039_cell004.1, root088_m3_q5F_vlo_039_cell004.2, root088_m3_q5F_vlo_039_cell005.1, root088_m3_q5F_vlo_039_cell005.2, root088_m3_q5F_vlo_039_cell006.1, root088_m3_q5F_vlo_039_cell006.2, root088_m3_q5F_vlo_039_cell007.1, root088_m3_q5F_vlo_039_cell007.2, root088_m3_q5F_vlo_039_cell008.1, root088_m3_q5F_vlo_039_cell008.2, root088_m3_q5F_vlo_039_cell009.1, root088_m3_q5F_vlo_039_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo05R004

end
