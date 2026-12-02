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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo06R006

open IK

private theorem root088_m3_q3F_vlo_048_cell000 :
    qlt (25437, 64000) (51023, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (25437, 64000) (51023, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell001 :
    qlt (51023, 128000) (12793, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (51023, 128000) (12793, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell002 :
    qlt (12793, 32000) (51321, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (12793, 32000) (51321, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell003 :
    qlt (51321, 128000) (5147, 12800) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (51321, 128000) (5147, 12800)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell004 :
    qlt (5147, 12800) (51619, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (5147, 12800) (51619, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell005 :
    qlt (51619, 128000) (6471, 16000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (51619, 128000) (6471, 16000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell006 :
    qlt (6471, 16000) (51917, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6471, 16000) (51917, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell007 :
    qlt (51917, 128000) (26033, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (51917, 128000) (26033, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell008 :
    qlt (26033, 64000) (10443, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (26033, 64000) (10443, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_048_cell009 :
    qlt (10443, 25600) (13091, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (10443, 25600) (13091, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (25437, 64000), (51023, 128000), (12793, 32000), (51321, 128000),
  (5147, 12800), (51619, 128000), (6471, 16000), (51917, 128000),
  (26033, 64000), (10443, 25600), (13091, 32000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_048_cell000.1, root088_m3_q3F_vlo_048_cell000.2, root088_m3_q3F_vlo_048_cell001.1, root088_m3_q3F_vlo_048_cell001.2, root088_m3_q3F_vlo_048_cell002.1, root088_m3_q3F_vlo_048_cell002.2, root088_m3_q3F_vlo_048_cell003.1, root088_m3_q3F_vlo_048_cell003.2, root088_m3_q3F_vlo_048_cell004.1, root088_m3_q3F_vlo_048_cell004.2, root088_m3_q3F_vlo_048_cell005.1, root088_m3_q3F_vlo_048_cell005.2, root088_m3_q3F_vlo_048_cell006.1, root088_m3_q3F_vlo_048_cell006.2, root088_m3_q3F_vlo_048_cell007.1, root088_m3_q3F_vlo_048_cell007.2, root088_m3_q3F_vlo_048_cell008.1, root088_m3_q3F_vlo_048_cell008.2, root088_m3_q3F_vlo_048_cell009.1, root088_m3_q3F_vlo_048_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo06R006

end
