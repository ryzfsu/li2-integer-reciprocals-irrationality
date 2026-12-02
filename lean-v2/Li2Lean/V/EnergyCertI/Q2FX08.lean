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

public import Li2Lean.V.EnergyCertI.Q2Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 1200..1205 of piece `x` (q = 2). -/
def q2F_x_048_b : List QF := [
  (1023751, 1024000), (4095253, 4096000), (2047751, 2048000), (8191253, 8192000),
  (4095751, 4096000), (8191751, 8192000), (1, 1)]

private theorem root088_m3_q2F_x_048_cell000 :
    qlt (1023751, 1024000) (4095253, 4096000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (1023751, 1024000) (4095253, 4096000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_048_cell001 :
    qlt (4095253, 4096000) (2047751, 2048000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4095253, 4096000) (2047751, 2048000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_048_cell002 :
    qlt (2047751, 2048000) (8191253, 8192000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (2047751, 2048000) (8191253, 8192000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_048_cell003 :
    qlt (8191253, 8192000) (4095751, 4096000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8191253, 8192000) (4095751, 4096000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_048_cell004 :
    qlt (4095751, 4096000) (8191751, 8192000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (4095751, 4096000) (8191751, 8192000)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_x_048_cell005 :
    qlt (8191751, 8192000) (1, 1) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .x) (8191751, 8192000) (1, 1)) (kxQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 6 cells, about 558 transcendental evaluations (field mode). -/
theorem q2F_x_048 :
    cellsOK (fieldUB q2D 2 vLogRF .x) (kxQ 2) q2F_x_048_b = true := by
  simp only [q2F_x_048_b, cellsOK, root088_m3_q2F_x_048_cell000.1, root088_m3_q2F_x_048_cell000.2, root088_m3_q2F_x_048_cell001.1, root088_m3_q2F_x_048_cell001.2, root088_m3_q2F_x_048_cell002.1, root088_m3_q2F_x_048_cell002.2, root088_m3_q2F_x_048_cell003.1, root088_m3_q2F_x_048_cell003.2, root088_m3_q2F_x_048_cell004.1, root088_m3_q2F_x_048_cell004.2, root088_m3_q2F_x_048_cell005.1, root088_m3_q2F_x_048_cell005.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
