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

public import Li2Lean.V.EnergyCertI.Q4Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 0..1 of piece `zpos` (q = 4). -/
def q4F_zpos_000_b : List QF := [
  (3, 5), (4, 5), (1, 1)]

private theorem root088_m3_q4F_zpos_000_cell000 :
    qlt (3, 5) (4, 5) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zpos) (3, 5) (4, 5)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zpos_000_cell001 :
    qlt (4, 5) (1, 1) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zpos) (4, 5) (1, 1)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 2 cells, about 372 transcendental evaluations (field mode). -/
theorem q4F_zpos_000 :
    cellsOK (fieldUB q4D 4 vLogRF .zpos) (kzQ 4) q4F_zpos_000_b = true := by
  simp only [q4F_zpos_000_b, cellsOK, root088_m3_q4F_zpos_000_cell000.1, root088_m3_q4F_zpos_000_cell000.2, root088_m3_q4F_zpos_000_cell001.1, root088_m3_q4F_zpos_000_cell001.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
