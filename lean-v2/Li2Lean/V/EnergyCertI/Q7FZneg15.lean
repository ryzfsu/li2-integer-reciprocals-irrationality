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


namespace Li2Lean.V.EnergyCertI

open IK

/-- Breakpoints of cells 1170..1182 of piece `zneg` (q = 7). -/
def q7F_zneg_090_b : List QF := [
  (-213, 320), (-53, 80), (-211, 320), (-21, 32),
  (-209, 320), (-13, 20), (-207, 320), (-103, 160),
  (-41, 64), (-51, 80), (-203, 320), (-101, 160),
  (-201, 320), (-5, 8)]

private theorem q7F_zneg_090_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-213, 320) (-53, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-53, 80) (-211, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-211, 320) (-21, 32)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-21, 32) (-209, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-209, 320) (-13, 20)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-13, 20) (-207, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-207, 320) (-103, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-103, 160) (-41, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell8 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-41, 64) (-51, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell9 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-51, 80) (-203, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell10 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-203, 320) (-101, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell11 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-101, 160) (-201, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_090_cell12 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-201, 320) (-5, 8)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 13 cells, about 2340 transcendental evaluations (field mode). -/
theorem q7F_zneg_090 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_090_b = true := by
  simp only [q7F_zneg_090_b, cellsOK, q7F_zneg_090_cell0, q7F_zneg_090_cell1, q7F_zneg_090_cell2, q7F_zneg_090_cell3, q7F_zneg_090_cell4, q7F_zneg_090_cell5, q7F_zneg_090_cell6, q7F_zneg_090_cell7, q7F_zneg_090_cell8, q7F_zneg_090_cell9, q7F_zneg_090_cell10, q7F_zneg_090_cell11, q7F_zneg_090_cell12]
  all_goals decide +kernel

/-- Breakpoints of cells 1183..1190 of piece `zneg` (q = 7). -/
def q7F_zneg_091_b : List QF := [
  (-5, 8), (-199, 320), (-99, 160), (-197, 320),
  (-49, 80), (-39, 64), (-97, 160), (-193, 320),
  (-3, 5)]

private theorem q7F_zneg_091_cell0 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-5, 8) (-199, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell1 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-199, 320) (-99, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell2 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-99, 160) (-197, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell3 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-197, 320) (-49, 80)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell4 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-49, 80) (-39, 64)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell5 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-39, 64) (-97, 160)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell6 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-97, 160) (-193, 320)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

private theorem q7F_zneg_091_cell7 :
    hiLt (fieldUB q7D 7 vLogRF .zneg (-193, 320) (-3, 5)) (kzQ 7) = true :=
  hiLt_of_fast (by decide +kernel)

/-- 8 cells, about 1440 transcendental evaluations (field mode). -/
theorem q7F_zneg_091 :
    cellsOK (fieldUB q7D 7 vLogRF .zneg) (kzQ 7) q7F_zneg_091_b = true := by
  simp only [q7F_zneg_091_b, cellsOK, q7F_zneg_091_cell0, q7F_zneg_091_cell1, q7F_zneg_091_cell2, q7F_zneg_091_cell3, q7F_zneg_091_cell4, q7F_zneg_091_cell5, q7F_zneg_091_cell6, q7F_zneg_091_cell7]
  all_goals decide +kernel

end Li2Lean.V.EnergyCertI

end
