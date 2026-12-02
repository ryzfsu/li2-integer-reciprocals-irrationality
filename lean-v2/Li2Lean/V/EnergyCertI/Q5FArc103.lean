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


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 126..130 of piece `arc1` (q = 5). -/
def q5F_arc1_021_b : List QF := [
  (123, 128), (31, 32), (125, 128), (63, 64),
  (127, 128), (1, 1)]

private theorem q5F_arc1_021_cell0 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (123, 128) (31, 32)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_021_cell1 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (31, 32) (125, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_021_cell2 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (125, 128) (63, 64)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_021_cell3 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (63, 64) (127, 128)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q5F_arc1_021_cell4 :
    hiLt (fieldUB q5D 5 vLogRF .arc1 (127, 128) (1, 1)) (kzQ 5) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 5 cells, about 1805 transcendental evaluations (field mode). -/
theorem q5F_arc1_021 :
    cellsOK (fieldUB q5D 5 vLogRF .arc1) (kzQ 5) q5F_arc1_021_b = true := by
  simp only [q5F_arc1_021_b, cellsOK, q5F_arc1_021_cell0, q5F_arc1_021_cell1, q5F_arc1_021_cell2, q5F_arc1_021_cell3, q5F_arc1_021_cell4]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
