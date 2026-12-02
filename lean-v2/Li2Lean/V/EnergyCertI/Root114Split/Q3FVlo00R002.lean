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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R002

open IK

private theorem root088_m3_q3F_vlo_002_cell000 :
    qlt (4153, 256000) (1691, 102400) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (4153, 256000) (1691, 102400)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell001 :
    qlt (1691, 102400) (2151, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1691, 102400) (2151, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell002 :
    qlt (2151, 128000) (8753, 512000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2151, 128000) (8753, 512000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell003 :
    qlt (8753, 512000) (4451, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (8753, 512000) (4451, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell004 :
    qlt (4451, 256000) (23, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (4451, 256000) (23, 1280)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell005 :
    qlt (23, 1280) (4749, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (23, 1280) (4749, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell006 :
    qlt (4749, 256000) (2449, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (4749, 256000) (2449, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell007 :
    qlt (2449, 128000) (5047, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2449, 128000) (5047, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell008 :
    qlt (5047, 256000) (1299, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (5047, 256000) (1299, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_002_cell009 :
    qlt (1299, 64000) (1069, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1299, 64000) (1069, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (4153, 256000), (1691, 102400), (2151, 128000), (8753, 512000),
  (4451, 256000), (23, 1280), (4749, 256000), (2449, 128000),
  (5047, 256000), (1299, 64000), (1069, 51200)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_002_cell000.1, root088_m3_q3F_vlo_002_cell000.2, root088_m3_q3F_vlo_002_cell001.1, root088_m3_q3F_vlo_002_cell001.2, root088_m3_q3F_vlo_002_cell002.1, root088_m3_q3F_vlo_002_cell002.2, root088_m3_q3F_vlo_002_cell003.1, root088_m3_q3F_vlo_002_cell003.2, root088_m3_q3F_vlo_002_cell004.1, root088_m3_q3F_vlo_002_cell004.2, root088_m3_q3F_vlo_002_cell005.1, root088_m3_q3F_vlo_002_cell005.2, root088_m3_q3F_vlo_002_cell006.1, root088_m3_q3F_vlo_002_cell006.2, root088_m3_q3F_vlo_002_cell007.1, root088_m3_q3F_vlo_002_cell007.2, root088_m3_q3F_vlo_002_cell008.1, root088_m3_q3F_vlo_002_cell008.2, root088_m3_q3F_vlo_002_cell009.1, root088_m3_q3F_vlo_002_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R002

end
