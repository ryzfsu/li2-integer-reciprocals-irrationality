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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo08R004

open IK

private theorem root088_m3_q5F_vlo_060_cell000 :
    qlt (3393, 6400) (68009, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (3393, 6400) (68009, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell001 :
    qlt (68009, 128000) (34079, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (68009, 128000) (34079, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell002 :
    qlt (34079, 64000) (68307, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (34079, 64000) (68307, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell003 :
    qlt (68307, 128000) (8557, 16000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (68307, 128000) (8557, 16000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell004 :
    qlt (8557, 16000) (13721, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (8557, 16000) (13721, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell005 :
    qlt (13721, 25600) (34377, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (13721, 25600) (34377, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell006 :
    qlt (34377, 64000) (68903, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (34377, 64000) (68903, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell007 :
    qlt (68903, 128000) (17263, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (68903, 128000) (17263, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell008 :
    qlt (17263, 32000) (69201, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (17263, 32000) (69201, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_060_cell009 :
    qlt (69201, 128000) (1387, 2560) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (69201, 128000) (1387, 2560)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (3393, 6400), (68009, 128000), (34079, 64000), (68307, 128000),
  (8557, 16000), (13721, 25600), (34377, 64000), (68903, 128000),
  (17263, 32000), (69201, 128000), (1387, 2560)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_060_cell000.1, root088_m3_q5F_vlo_060_cell000.2, root088_m3_q5F_vlo_060_cell001.1, root088_m3_q5F_vlo_060_cell001.2, root088_m3_q5F_vlo_060_cell002.1, root088_m3_q5F_vlo_060_cell002.2, root088_m3_q5F_vlo_060_cell003.1, root088_m3_q5F_vlo_060_cell003.2, root088_m3_q5F_vlo_060_cell004.1, root088_m3_q5F_vlo_060_cell004.2, root088_m3_q5F_vlo_060_cell005.1, root088_m3_q5F_vlo_060_cell005.2, root088_m3_q5F_vlo_060_cell006.1, root088_m3_q5F_vlo_060_cell006.2, root088_m3_q5F_vlo_060_cell007.1, root088_m3_q5F_vlo_060_cell007.2, root088_m3_q5F_vlo_060_cell008.1, root088_m3_q5F_vlo_060_cell008.2, root088_m3_q5F_vlo_060_cell009.1, root088_m3_q5F_vlo_060_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo08R004

end
