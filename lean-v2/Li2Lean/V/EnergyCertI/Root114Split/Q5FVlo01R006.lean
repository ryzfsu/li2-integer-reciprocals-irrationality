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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo01R006

open IK

private theorem root088_m3_q5F_vlo_013_cell000 :
    qlt (4049, 51200) (10197, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (4049, 51200) (10197, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell001 :
    qlt (10197, 128000) (20543, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (10197, 128000) (20543, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell002 :
    qlt (20543, 256000) (5173, 64000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (20543, 256000) (5173, 64000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell003 :
    qlt (5173, 64000) (20841, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (5173, 64000) (20841, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell004 :
    qlt (20841, 256000) (2099, 25600) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (20841, 256000) (2099, 25600)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell005 :
    qlt (2099, 25600) (21139, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (2099, 25600) (21139, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell006 :
    qlt (21139, 256000) (2661, 32000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (21139, 256000) (2661, 32000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell007 :
    qlt (2661, 32000) (21437, 256000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (2661, 32000) (21437, 256000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell008 :
    qlt (21437, 256000) (10793, 128000) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (21437, 256000) (10793, 128000)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q5F_vlo_013_cell009 :
    qlt (10793, 128000) (4347, 51200) = true ∧ hiLt ((fieldUB q5D 5 vLogRF .vlo) (10793, 128000) (4347, 51200)) (kvQ 5) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q5D 5 vLogRF .vlo) (kvQ 5) [
  (4049, 51200), (10197, 128000), (20543, 256000), (5173, 64000),
  (20841, 256000), (2099, 25600), (21139, 256000), (2661, 32000),
  (21437, 256000), (10793, 128000), (4347, 51200)] = true := by
  simp only [cellsOK, root088_m3_q5F_vlo_013_cell000.1, root088_m3_q5F_vlo_013_cell000.2, root088_m3_q5F_vlo_013_cell001.1, root088_m3_q5F_vlo_013_cell001.2, root088_m3_q5F_vlo_013_cell002.1, root088_m3_q5F_vlo_013_cell002.2, root088_m3_q5F_vlo_013_cell003.1, root088_m3_q5F_vlo_013_cell003.2, root088_m3_q5F_vlo_013_cell004.1, root088_m3_q5F_vlo_013_cell004.2, root088_m3_q5F_vlo_013_cell005.1, root088_m3_q5F_vlo_013_cell005.2, root088_m3_q5F_vlo_013_cell006.1, root088_m3_q5F_vlo_013_cell006.2, root088_m3_q5F_vlo_013_cell007.1, root088_m3_q5F_vlo_013_cell007.2, root088_m3_q5F_vlo_013_cell008.1, root088_m3_q5F_vlo_013_cell008.2, root088_m3_q5F_vlo_013_cell009.1, root088_m3_q5F_vlo_013_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q5FVlo01R006

end
