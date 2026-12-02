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

/-- Breakpoints of cells 588..599 of piece `zneg` (q = 2). -/
def q2F_zneg_049_b : List QF := [
  (-901, 1280), (-359, 512), (-447, 640), (-1781, 2560),
  (-887, 1280), (-1767, 2560), (-11, 16), (-1753, 2560),
  (-873, 1280), (-1739, 2560), (-433, 640), (-345, 512),
  (-859, 1280)]

private theorem root088_m3_q2F_zneg_049_cell000 :
    qlt (-901, 1280) (-359, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-901, 1280) (-359, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell001 :
    qlt (-359, 512) (-447, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-359, 512) (-447, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell002 :
    qlt (-447, 640) (-1781, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-447, 640) (-1781, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell003 :
    qlt (-1781, 2560) (-887, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1781, 2560) (-887, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell004 :
    qlt (-887, 1280) (-1767, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-887, 1280) (-1767, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell005 :
    qlt (-1767, 2560) (-11, 16) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1767, 2560) (-11, 16)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell006 :
    qlt (-11, 16) (-1753, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-11, 16) (-1753, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell007 :
    qlt (-1753, 2560) (-873, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1753, 2560) (-873, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell008 :
    qlt (-873, 1280) (-1739, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-873, 1280) (-1739, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell009 :
    qlt (-1739, 2560) (-433, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1739, 2560) (-433, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell010 :
    qlt (-433, 640) (-345, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-433, 640) (-345, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_049_cell011 :
    qlt (-345, 512) (-859, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-345, 512) (-859, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_049 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_049_b = true := by
  simp only [q2F_zneg_049_b, cellsOK, root088_m3_q2F_zneg_049_cell000.1, root088_m3_q2F_zneg_049_cell000.2, root088_m3_q2F_zneg_049_cell001.1, root088_m3_q2F_zneg_049_cell001.2, root088_m3_q2F_zneg_049_cell002.1, root088_m3_q2F_zneg_049_cell002.2, root088_m3_q2F_zneg_049_cell003.1, root088_m3_q2F_zneg_049_cell003.2, root088_m3_q2F_zneg_049_cell004.1, root088_m3_q2F_zneg_049_cell004.2, root088_m3_q2F_zneg_049_cell005.1, root088_m3_q2F_zneg_049_cell005.2, root088_m3_q2F_zneg_049_cell006.1, root088_m3_q2F_zneg_049_cell006.2, root088_m3_q2F_zneg_049_cell007.1, root088_m3_q2F_zneg_049_cell007.2, root088_m3_q2F_zneg_049_cell008.1, root088_m3_q2F_zneg_049_cell008.2, root088_m3_q2F_zneg_049_cell009.1, root088_m3_q2F_zneg_049_cell009.2, root088_m3_q2F_zneg_049_cell010.1, root088_m3_q2F_zneg_049_cell010.2, root088_m3_q2F_zneg_049_cell011.1, root088_m3_q2F_zneg_049_cell011.2, Bool.true_and]

/-- Breakpoints of cells 600..611 of piece `zneg` (q = 2). -/
def q2F_zneg_050_b : List QF := [
  (-859, 1280), (-1711, 2560), (-213, 320), (-1697, 2560),
  (-169, 256), (-1683, 2560), (-419, 640), (-1669, 2560),
  (-831, 1280), (-331, 512), (-103, 160), (-1641, 2560),
  (-817, 1280)]

private theorem root088_m3_q2F_zneg_050_cell000 :
    qlt (-859, 1280) (-1711, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-859, 1280) (-1711, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell001 :
    qlt (-1711, 2560) (-213, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1711, 2560) (-213, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell002 :
    qlt (-213, 320) (-1697, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-213, 320) (-1697, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell003 :
    qlt (-1697, 2560) (-169, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1697, 2560) (-169, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell004 :
    qlt (-169, 256) (-1683, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-169, 256) (-1683, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell005 :
    qlt (-1683, 2560) (-419, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1683, 2560) (-419, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell006 :
    qlt (-419, 640) (-1669, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-419, 640) (-1669, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell007 :
    qlt (-1669, 2560) (-831, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1669, 2560) (-831, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell008 :
    qlt (-831, 1280) (-331, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-831, 1280) (-331, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell009 :
    qlt (-331, 512) (-103, 160) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-331, 512) (-103, 160)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell010 :
    qlt (-103, 160) (-1641, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-103, 160) (-1641, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_050_cell011 :
    qlt (-1641, 2560) (-817, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1641, 2560) (-817, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_050 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_050_b = true := by
  simp only [q2F_zneg_050_b, cellsOK, root088_m3_q2F_zneg_050_cell000.1, root088_m3_q2F_zneg_050_cell000.2, root088_m3_q2F_zneg_050_cell001.1, root088_m3_q2F_zneg_050_cell001.2, root088_m3_q2F_zneg_050_cell002.1, root088_m3_q2F_zneg_050_cell002.2, root088_m3_q2F_zneg_050_cell003.1, root088_m3_q2F_zneg_050_cell003.2, root088_m3_q2F_zneg_050_cell004.1, root088_m3_q2F_zneg_050_cell004.2, root088_m3_q2F_zneg_050_cell005.1, root088_m3_q2F_zneg_050_cell005.2, root088_m3_q2F_zneg_050_cell006.1, root088_m3_q2F_zneg_050_cell006.2, root088_m3_q2F_zneg_050_cell007.1, root088_m3_q2F_zneg_050_cell007.2, root088_m3_q2F_zneg_050_cell008.1, root088_m3_q2F_zneg_050_cell008.2, root088_m3_q2F_zneg_050_cell009.1, root088_m3_q2F_zneg_050_cell009.2, root088_m3_q2F_zneg_050_cell010.1, root088_m3_q2F_zneg_050_cell010.2, root088_m3_q2F_zneg_050_cell011.1, root088_m3_q2F_zneg_050_cell011.2, Bool.true_and]

/-- Breakpoints of cells 612..623 of piece `zneg` (q = 2). -/
def q2F_zneg_051_b : List QF := [
  (-817, 1280), (-1627, 2560), (-81, 128), (-1613, 2560),
  (-803, 1280), (-1599, 2560), (-199, 320), (-317, 512),
  (-789, 1280), (-1571, 2560), (-391, 640), (-1557, 2560),
  (-155, 256)]

private theorem root088_m3_q2F_zneg_051_cell000 :
    qlt (-817, 1280) (-1627, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-817, 1280) (-1627, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell001 :
    qlt (-1627, 2560) (-81, 128) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1627, 2560) (-81, 128)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell002 :
    qlt (-81, 128) (-1613, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-81, 128) (-1613, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell003 :
    qlt (-1613, 2560) (-803, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1613, 2560) (-803, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell004 :
    qlt (-803, 1280) (-1599, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-803, 1280) (-1599, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell005 :
    qlt (-1599, 2560) (-199, 320) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1599, 2560) (-199, 320)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell006 :
    qlt (-199, 320) (-317, 512) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-199, 320) (-317, 512)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell007 :
    qlt (-317, 512) (-789, 1280) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-317, 512) (-789, 1280)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell008 :
    qlt (-789, 1280) (-1571, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-789, 1280) (-1571, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell009 :
    qlt (-1571, 2560) (-391, 640) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1571, 2560) (-391, 640)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell010 :
    qlt (-391, 640) (-1557, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-391, 640) (-1557, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_051_cell011 :
    qlt (-1557, 2560) (-155, 256) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1557, 2560) (-155, 256)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2280 transcendental evaluations (field mode). -/
theorem q2F_zneg_051 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_051_b = true := by
  simp only [q2F_zneg_051_b, cellsOK, root088_m3_q2F_zneg_051_cell000.1, root088_m3_q2F_zneg_051_cell000.2, root088_m3_q2F_zneg_051_cell001.1, root088_m3_q2F_zneg_051_cell001.2, root088_m3_q2F_zneg_051_cell002.1, root088_m3_q2F_zneg_051_cell002.2, root088_m3_q2F_zneg_051_cell003.1, root088_m3_q2F_zneg_051_cell003.2, root088_m3_q2F_zneg_051_cell004.1, root088_m3_q2F_zneg_051_cell004.2, root088_m3_q2F_zneg_051_cell005.1, root088_m3_q2F_zneg_051_cell005.2, root088_m3_q2F_zneg_051_cell006.1, root088_m3_q2F_zneg_051_cell006.2, root088_m3_q2F_zneg_051_cell007.1, root088_m3_q2F_zneg_051_cell007.2, root088_m3_q2F_zneg_051_cell008.1, root088_m3_q2F_zneg_051_cell008.2, root088_m3_q2F_zneg_051_cell009.1, root088_m3_q2F_zneg_051_cell009.2, root088_m3_q2F_zneg_051_cell010.1, root088_m3_q2F_zneg_051_cell010.2, root088_m3_q2F_zneg_051_cell011.1, root088_m3_q2F_zneg_051_cell011.2, Bool.true_and]

/-- Breakpoints of cells 624..625 of piece `zneg` (q = 2). -/
def q2F_zneg_052_b : List QF := [
  (-155, 256), (-1543, 2560), (-3, 5)]

private theorem root088_m3_q2F_zneg_052_cell000 :
    qlt (-155, 256) (-1543, 2560) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-155, 256) (-1543, 2560)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_zneg_052_cell001 :
    qlt (-1543, 2560) (-3, 5) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .zneg) (-1543, 2560) (-3, 5)) (kzQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 2 cells, about 380 transcendental evaluations (field mode). -/
theorem q2F_zneg_052 :
    cellsOK (fieldUB q2D 2 vLogRF .zneg) (kzQ 2) q2F_zneg_052_b = true := by
  simp only [q2F_zneg_052_b, cellsOK, root088_m3_q2F_zneg_052_cell000.1, root088_m3_q2F_zneg_052_cell000.2, root088_m3_q2F_zneg_052_cell001.1, root088_m3_q2F_zneg_052_cell001.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
