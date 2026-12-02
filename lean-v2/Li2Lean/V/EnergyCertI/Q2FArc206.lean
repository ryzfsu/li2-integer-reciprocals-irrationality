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

/-- Breakpoints of cells 252..255 of piece `arc2` (q = 2). -/
def q2F_arc2_042_b : List QF := [
  (63, 64), (253, 256), (127, 128), (255, 256),
  (1, 1)]

private theorem root088_m3_q2F_arc2_042_cell000 :
    qlt (63, 64) (253, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (63, 64) (253, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_042_cell001 :
    qlt (253, 256) (127, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (253, 256) (127, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_042_cell002 :
    qlt (127, 128) (255, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (127, 128) (255, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_arc2_042_cell003 :
    qlt (255, 256) (1, 1) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .arc2) (255, 256) (1, 1)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 4 cells, about 1492 transcendental evaluations (field mode). -/
theorem q2F_arc2_042 :
    cellsOK (fieldUB q2D 2 vLogRF .arc2) (kzQ 2) q2F_arc2_042_b = true := by
  simp only [q2F_arc2_042_b, cellsOK, root088_m3_q2F_arc2_042_cell000.1, root088_m3_q2F_arc2_042_cell000.2, root088_m3_q2F_arc2_042_cell001.1, root088_m3_q2F_arc2_042_cell001.2, root088_m3_q2F_arc2_042_cell002.1, root088_m3_q2F_arc2_042_cell002.2, root088_m3_q2F_arc2_042_cell003.1, root088_m3_q2F_arc2_042_cell003.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
