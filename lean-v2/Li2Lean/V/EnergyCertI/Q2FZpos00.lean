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

/-- Breakpoints of cells 0..3 of piece `zpos` (q = 2). -/
def q2F_zpos_000_b : List QF := [
  (3, 5), (7, 10), (4, 5), (9, 10),
  (1, 1)]

private theorem root088_m3_q2F_zpos_000_cell000 :
    qlt (3, 5) (7, 10) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zpos) (3, 5) (7, 10)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zpos_000_cell001 :
    qlt (7, 10) (4, 5) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zpos) (7, 10) (4, 5)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zpos_000_cell002 :
    qlt (4, 5) (9, 10) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zpos) (4, 5) (9, 10)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zpos_000_cell003 :
    qlt (9, 10) (1, 1) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zpos) (9, 10) (1, 1)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 4 cells, about 760 transcendental evaluations (field mode). -/
theorem q2F_zpos_000 :
    cellsOK (fieldUB q2D 2 vLogRF .zpos) (kzQ 2) q2F_zpos_000_b = true := by
  simp only [q2F_zpos_000_b, cellsOK, root088_m3_q2F_zpos_000_cell000.1, root088_m3_q2F_zpos_000_cell000.2, root088_m3_q2F_zpos_000_cell001.1, root088_m3_q2F_zpos_000_cell001.2, root088_m3_q2F_zpos_000_cell002.1, root088_m3_q2F_zpos_000_cell002.2, root088_m3_q2F_zpos_000_cell003.1, root088_m3_q2F_zpos_000_cell003.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
