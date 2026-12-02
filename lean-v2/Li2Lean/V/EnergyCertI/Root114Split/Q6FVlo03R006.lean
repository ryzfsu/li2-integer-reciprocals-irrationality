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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R006

open IK

private theorem root088_m3_q6F_vlo_027_cell000 :
    qlt (10239, 64000) (8221, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10239, 64000) (8221, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell001 :
    qlt (8221, 51200) (20627, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (8221, 51200) (20627, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell002 :
    qlt (20627, 128000) (41403, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (20627, 128000) (41403, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell003 :
    qlt (41403, 256000) (2597, 16000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (41403, 256000) (2597, 16000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell004 :
    qlt (2597, 16000) (41701, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (2597, 16000) (41701, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell005 :
    qlt (41701, 256000) (837, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (41701, 256000) (837, 5120)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell006 :
    qlt (837, 5120) (41999, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (837, 5120) (41999, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell007 :
    qlt (41999, 256000) (10537, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (41999, 256000) (10537, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell008 :
    qlt (10537, 64000) (42297, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (10537, 64000) (42297, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_027_cell009 :
    qlt (42297, 256000) (21223, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (42297, 256000) (21223, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (10239, 64000), (8221, 51200), (20627, 128000), (41403, 256000),
  (2597, 16000), (41701, 256000), (837, 5120), (41999, 256000),
  (10537, 64000), (42297, 256000), (21223, 128000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_027_cell000.1, root088_m3_q6F_vlo_027_cell000.2, root088_m3_q6F_vlo_027_cell001.1, root088_m3_q6F_vlo_027_cell001.2, root088_m3_q6F_vlo_027_cell002.1, root088_m3_q6F_vlo_027_cell002.2, root088_m3_q6F_vlo_027_cell003.1, root088_m3_q6F_vlo_027_cell003.2, root088_m3_q6F_vlo_027_cell004.1, root088_m3_q6F_vlo_027_cell004.2, root088_m3_q6F_vlo_027_cell005.1, root088_m3_q6F_vlo_027_cell005.2, root088_m3_q6F_vlo_027_cell006.1, root088_m3_q6F_vlo_027_cell006.2, root088_m3_q6F_vlo_027_cell007.1, root088_m3_q6F_vlo_027_cell007.2, root088_m3_q6F_vlo_027_cell008.1, root088_m3_q6F_vlo_027_cell008.2, root088_m3_q6F_vlo_027_cell009.1, root088_m3_q6F_vlo_027_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo03R006

end
