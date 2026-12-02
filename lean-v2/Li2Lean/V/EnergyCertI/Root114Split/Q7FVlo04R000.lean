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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo04R000

open IK

private theorem root088_m3_q7F_vlo_028_cell000 :
    qlt (21521, 128000) (2167, 12800) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (21521, 128000) (2167, 12800)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell001 :
    qlt (2167, 12800) (43489, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (2167, 12800) (43489, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell002 :
    qlt (43489, 256000) (21819, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (43489, 256000) (21819, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell003 :
    qlt (21819, 128000) (43787, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (21819, 128000) (43787, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell004 :
    qlt (43787, 256000) (1373, 8000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (43787, 256000) (1373, 8000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell005 :
    qlt (1373, 8000) (8817, 51200) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (1373, 8000) (8817, 51200)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell006 :
    qlt (8817, 51200) (22117, 128000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (8817, 51200) (22117, 128000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell007 :
    qlt (22117, 128000) (44383, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (22117, 128000) (44383, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell008 :
    qlt (44383, 256000) (11133, 64000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (44383, 256000) (11133, 64000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q7F_vlo_028_cell009 :
    qlt (11133, 64000) (44681, 256000) = true ∧ hiLt ((fieldUB q7D 7 vLogRF .vlo) (11133, 64000) (44681, 256000)) (kvQ 7) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q7D 7 vLogRF .vlo) (kvQ 7) [
  (21521, 128000), (2167, 12800), (43489, 256000), (21819, 128000),
  (43787, 256000), (1373, 8000), (8817, 51200), (22117, 128000),
  (44383, 256000), (11133, 64000), (44681, 256000)] = true := by
  simp only [cellsOK, root088_m3_q7F_vlo_028_cell000.1, root088_m3_q7F_vlo_028_cell000.2, root088_m3_q7F_vlo_028_cell001.1, root088_m3_q7F_vlo_028_cell001.2, root088_m3_q7F_vlo_028_cell002.1, root088_m3_q7F_vlo_028_cell002.2, root088_m3_q7F_vlo_028_cell003.1, root088_m3_q7F_vlo_028_cell003.2, root088_m3_q7F_vlo_028_cell004.1, root088_m3_q7F_vlo_028_cell004.2, root088_m3_q7F_vlo_028_cell005.1, root088_m3_q7F_vlo_028_cell005.2, root088_m3_q7F_vlo_028_cell006.1, root088_m3_q7F_vlo_028_cell006.2, root088_m3_q7F_vlo_028_cell007.1, root088_m3_q7F_vlo_028_cell007.2, root088_m3_q7F_vlo_028_cell008.1, root088_m3_q7F_vlo_028_cell008.2, root088_m3_q7F_vlo_028_cell009.1, root088_m3_q7F_vlo_028_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q7FVlo04R000

end
