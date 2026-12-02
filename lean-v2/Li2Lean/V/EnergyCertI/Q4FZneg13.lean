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

/-- Breakpoints of cells 1092..1100 of piece `zneg` (q = 4). -/
def q4F_zneg_091_b : List QF := [
  (-645, 1024), (-401, 640), (-3191, 5120), (-1587, 2560),
  (-3157, 5120), (-157, 256), (-3123, 5120), (-1553, 2560),
  (-3089, 5120), (-3, 5)]

private theorem root088_m3_q4F_zneg_091_cell000 :
    qlt (-645, 1024) (-401, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-645, 1024) (-401, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell001 :
    qlt (-401, 640) (-3191, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-401, 640) (-3191, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell002 :
    qlt (-3191, 5120) (-1587, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3191, 5120) (-1587, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell003 :
    qlt (-1587, 2560) (-3157, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1587, 2560) (-3157, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell004 :
    qlt (-3157, 5120) (-157, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3157, 5120) (-157, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell005 :
    qlt (-157, 256) (-3123, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-157, 256) (-3123, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell006 :
    qlt (-3123, 5120) (-1553, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3123, 5120) (-1553, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell007 :
    qlt (-1553, 2560) (-3089, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1553, 2560) (-3089, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_091_cell008 :
    qlt (-3089, 5120) (-3, 5) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-3089, 5120) (-3, 5)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 9 cells, about 1674 transcendental evaluations (field mode). -/
theorem q4F_zneg_091 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_091_b = true := by
  simp only [q4F_zneg_091_b, cellsOK, root088_m3_q4F_zneg_091_cell000.1, root088_m3_q4F_zneg_091_cell000.2, root088_m3_q4F_zneg_091_cell001.1, root088_m3_q4F_zneg_091_cell001.2, root088_m3_q4F_zneg_091_cell002.1, root088_m3_q4F_zneg_091_cell002.2, root088_m3_q4F_zneg_091_cell003.1, root088_m3_q4F_zneg_091_cell003.2, root088_m3_q4F_zneg_091_cell004.1, root088_m3_q4F_zneg_091_cell004.2, root088_m3_q4F_zneg_091_cell005.1, root088_m3_q4F_zneg_091_cell005.2, root088_m3_q4F_zneg_091_cell006.1, root088_m3_q4F_zneg_091_cell006.2, root088_m3_q4F_zneg_091_cell007.1, root088_m3_q4F_zneg_091_cell007.2, root088_m3_q4F_zneg_091_cell008.1, root088_m3_q4F_zneg_091_cell008.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
