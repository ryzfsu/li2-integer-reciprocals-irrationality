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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R002

open IK

private theorem root088_m3_q6F_vlo_030_cell000 :
    qlt (22713, 128000) (1823, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (22713, 128000) (1823, 10240)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell001 :
    qlt (1823, 10240) (11431, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (1823, 10240) (11431, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell002 :
    qlt (11431, 64000) (45873, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (11431, 64000) (45873, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell003 :
    qlt (45873, 256000) (23011, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (45873, 256000) (23011, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell004 :
    qlt (23011, 128000) (46171, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (23011, 128000) (46171, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell005 :
    qlt (46171, 256000) (579, 3200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (46171, 256000) (579, 3200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell006 :
    qlt (579, 3200) (46469, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (579, 3200) (46469, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell007 :
    qlt (46469, 256000) (23309, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (46469, 256000) (23309, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell008 :
    qlt (23309, 128000) (11729, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (23309, 128000) (11729, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_030_cell009 :
    qlt (11729, 64000) (23607, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (11729, 64000) (23607, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (22713, 128000), (1823, 10240), (11431, 64000), (45873, 256000),
  (23011, 128000), (46171, 256000), (579, 3200), (46469, 256000),
  (23309, 128000), (11729, 64000), (23607, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_030_cell000.1, root088_m3_q6F_vlo_030_cell000.2, root088_m3_q6F_vlo_030_cell001.1, root088_m3_q6F_vlo_030_cell001.2, root088_m3_q6F_vlo_030_cell002.1, root088_m3_q6F_vlo_030_cell002.2, root088_m3_q6F_vlo_030_cell003.1, root088_m3_q6F_vlo_030_cell003.2, root088_m3_q6F_vlo_030_cell004.1, root088_m3_q6F_vlo_030_cell004.2, root088_m3_q6F_vlo_030_cell005.1, root088_m3_q6F_vlo_030_cell005.2, root088_m3_q6F_vlo_030_cell006.1, root088_m3_q6F_vlo_030_cell006.2, root088_m3_q6F_vlo_030_cell007.1, root088_m3_q6F_vlo_030_cell007.2, root088_m3_q6F_vlo_030_cell008.1, root088_m3_q6F_vlo_030_cell008.2, root088_m3_q6F_vlo_030_cell009.1, root088_m3_q6F_vlo_030_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo04R002

end
