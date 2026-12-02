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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo08R001

open IK

private theorem root088_m3_q3F_vlo_057_cell000 :
    qlt (16071, 32000) (64433, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (16071, 32000) (64433, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell001 :
    qlt (64433, 128000) (32291, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (64433, 128000) (32291, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell002 :
    qlt (32291, 64000) (64731, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (32291, 64000) (64731, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell003 :
    qlt (64731, 128000) (811, 1600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (64731, 128000) (811, 1600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell004 :
    qlt (811, 1600) (65029, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (811, 1600) (65029, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell005 :
    qlt (65029, 128000) (32589, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (65029, 128000) (32589, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell006 :
    qlt (32589, 64000) (65327, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (32589, 64000) (65327, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell007 :
    qlt (65327, 128000) (16369, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (65327, 128000) (16369, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell008 :
    qlt (16369, 32000) (525, 1024) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (16369, 32000) (525, 1024)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_057_cell009 :
    qlt (525, 1024) (32887, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (525, 1024) (32887, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (16071, 32000), (64433, 128000), (32291, 64000), (64731, 128000),
  (811, 1600), (65029, 128000), (32589, 64000), (65327, 128000),
  (16369, 32000), (525, 1024), (32887, 64000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_057_cell000.1, root088_m3_q3F_vlo_057_cell000.2, root088_m3_q3F_vlo_057_cell001.1, root088_m3_q3F_vlo_057_cell001.2, root088_m3_q3F_vlo_057_cell002.1, root088_m3_q3F_vlo_057_cell002.2, root088_m3_q3F_vlo_057_cell003.1, root088_m3_q3F_vlo_057_cell003.2, root088_m3_q3F_vlo_057_cell004.1, root088_m3_q3F_vlo_057_cell004.2, root088_m3_q3F_vlo_057_cell005.1, root088_m3_q3F_vlo_057_cell005.2, root088_m3_q3F_vlo_057_cell006.1, root088_m3_q3F_vlo_057_cell006.2, root088_m3_q3F_vlo_057_cell007.1, root088_m3_q3F_vlo_057_cell007.2, root088_m3_q3F_vlo_057_cell008.1, root088_m3_q3F_vlo_057_cell008.2, root088_m3_q3F_vlo_057_cell009.1, root088_m3_q3F_vlo_057_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo08R001

end
