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

/-- Breakpoints of cells 60..69 of piece `vlo` (q = 2). -/
def q2F_vlo_006_b : List QF := [
  (907, 25600), (9219, 256000), (1171, 32000), (9517, 256000),
  (4833, 128000), (1963, 51200), (2491, 64000), (10113, 256000),
  (5131, 128000), (10411, 256000), (33, 800)]

private theorem root088_m3_q2F_vlo_006_cell000 :
    qlt (907, 25600) (9219, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (907, 25600) (9219, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell001 :
    qlt (9219, 256000) (1171, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9219, 256000) (1171, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell002 :
    qlt (1171, 32000) (9517, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1171, 32000) (9517, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell003 :
    qlt (9517, 256000) (4833, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (9517, 256000) (4833, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell004 :
    qlt (4833, 128000) (1963, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4833, 128000) (1963, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell005 :
    qlt (1963, 51200) (2491, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1963, 51200) (2491, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell006 :
    qlt (2491, 64000) (10113, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2491, 64000) (10113, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell007 :
    qlt (10113, 256000) (5131, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10113, 256000) (5131, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell008 :
    qlt (5131, 128000) (10411, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5131, 128000) (10411, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_006_cell009 :
    qlt (10411, 256000) (33, 800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10411, 256000) (33, 800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_006 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_006_b = true := by
  simp only [q2F_vlo_006_b, cellsOK, root088_m3_q2F_vlo_006_cell000.1, root088_m3_q2F_vlo_006_cell000.2, root088_m3_q2F_vlo_006_cell001.1, root088_m3_q2F_vlo_006_cell001.2, root088_m3_q2F_vlo_006_cell002.1, root088_m3_q2F_vlo_006_cell002.2, root088_m3_q2F_vlo_006_cell003.1, root088_m3_q2F_vlo_006_cell003.2, root088_m3_q2F_vlo_006_cell004.1, root088_m3_q2F_vlo_006_cell004.2, root088_m3_q2F_vlo_006_cell005.1, root088_m3_q2F_vlo_006_cell005.2, root088_m3_q2F_vlo_006_cell006.1, root088_m3_q2F_vlo_006_cell006.2, root088_m3_q2F_vlo_006_cell007.1, root088_m3_q2F_vlo_006_cell007.2, root088_m3_q2F_vlo_006_cell008.1, root088_m3_q2F_vlo_006_cell008.2, root088_m3_q2F_vlo_006_cell009.1, root088_m3_q2F_vlo_006_cell009.2, Bool.true_and]

/-- Breakpoints of cells 70..79 of piece `vlo` (q = 2). -/
def q2F_vlo_007_b : List QF := [
  (33, 800), (10709, 256000), (5429, 128000), (11007, 256000),
  (2789, 64000), (2261, 51200), (5727, 128000), (11603, 256000),
  (1469, 32000), (11901, 256000), (241, 5120)]

private theorem root088_m3_q2F_vlo_007_cell000 :
    qlt (33, 800) (10709, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (33, 800) (10709, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell001 :
    qlt (10709, 256000) (5429, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (10709, 256000) (5429, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell002 :
    qlt (5429, 128000) (11007, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5429, 128000) (11007, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell003 :
    qlt (11007, 256000) (2789, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11007, 256000) (2789, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell004 :
    qlt (2789, 64000) (2261, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2789, 64000) (2261, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell005 :
    qlt (2261, 51200) (5727, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2261, 51200) (5727, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell006 :
    qlt (5727, 128000) (11603, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (5727, 128000) (11603, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell007 :
    qlt (11603, 256000) (1469, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11603, 256000) (1469, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell008 :
    qlt (1469, 32000) (11901, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1469, 32000) (11901, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_007_cell009 :
    qlt (11901, 256000) (241, 5120) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (11901, 256000) (241, 5120)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_007 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_007_b = true := by
  simp only [q2F_vlo_007_b, cellsOK, root088_m3_q2F_vlo_007_cell000.1, root088_m3_q2F_vlo_007_cell000.2, root088_m3_q2F_vlo_007_cell001.1, root088_m3_q2F_vlo_007_cell001.2, root088_m3_q2F_vlo_007_cell002.1, root088_m3_q2F_vlo_007_cell002.2, root088_m3_q2F_vlo_007_cell003.1, root088_m3_q2F_vlo_007_cell003.2, root088_m3_q2F_vlo_007_cell004.1, root088_m3_q2F_vlo_007_cell004.2, root088_m3_q2F_vlo_007_cell005.1, root088_m3_q2F_vlo_007_cell005.2, root088_m3_q2F_vlo_007_cell006.1, root088_m3_q2F_vlo_007_cell006.2, root088_m3_q2F_vlo_007_cell007.1, root088_m3_q2F_vlo_007_cell007.2, root088_m3_q2F_vlo_007_cell008.1, root088_m3_q2F_vlo_007_cell008.2, root088_m3_q2F_vlo_007_cell009.1, root088_m3_q2F_vlo_007_cell009.2, Bool.true_and]

/-- Breakpoints of cells 80..89 of piece `vlo` (q = 2). -/
def q2F_vlo_008_b : List QF := [
  (241, 5120), (12199, 256000), (3087, 64000), (12497, 256000),
  (6323, 128000), (2559, 51200), (809, 16000), (13093, 256000),
  (6621, 128000), (13391, 256000), (677, 12800)]

private theorem root088_m3_q2F_vlo_008_cell000 :
    qlt (241, 5120) (12199, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (241, 5120) (12199, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell001 :
    qlt (12199, 256000) (3087, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12199, 256000) (3087, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell002 :
    qlt (3087, 64000) (12497, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3087, 64000) (12497, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell003 :
    qlt (12497, 256000) (6323, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (12497, 256000) (6323, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell004 :
    qlt (6323, 128000) (2559, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6323, 128000) (2559, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell005 :
    qlt (2559, 51200) (809, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2559, 51200) (809, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell006 :
    qlt (809, 16000) (13093, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (809, 16000) (13093, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell007 :
    qlt (13093, 256000) (6621, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13093, 256000) (6621, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell008 :
    qlt (6621, 128000) (13391, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6621, 128000) (13391, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_008_cell009 :
    qlt (13391, 256000) (677, 12800) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13391, 256000) (677, 12800)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_008 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_008_b = true := by
  simp only [q2F_vlo_008_b, cellsOK, root088_m3_q2F_vlo_008_cell000.1, root088_m3_q2F_vlo_008_cell000.2, root088_m3_q2F_vlo_008_cell001.1, root088_m3_q2F_vlo_008_cell001.2, root088_m3_q2F_vlo_008_cell002.1, root088_m3_q2F_vlo_008_cell002.2, root088_m3_q2F_vlo_008_cell003.1, root088_m3_q2F_vlo_008_cell003.2, root088_m3_q2F_vlo_008_cell004.1, root088_m3_q2F_vlo_008_cell004.2, root088_m3_q2F_vlo_008_cell005.1, root088_m3_q2F_vlo_008_cell005.2, root088_m3_q2F_vlo_008_cell006.1, root088_m3_q2F_vlo_008_cell006.2, root088_m3_q2F_vlo_008_cell007.1, root088_m3_q2F_vlo_008_cell007.2, root088_m3_q2F_vlo_008_cell008.1, root088_m3_q2F_vlo_008_cell008.2, root088_m3_q2F_vlo_008_cell009.1, root088_m3_q2F_vlo_008_cell009.2, Bool.true_and]

/-- Breakpoints of cells 90..99 of piece `vlo` (q = 2). -/
def q2F_vlo_009_b : List QF := [
  (677, 12800), (13689, 256000), (6919, 128000), (13987, 256000),
  (1767, 32000), (2857, 51200), (7217, 128000), (14583, 256000),
  (3683, 64000), (14881, 256000), (1503, 25600)]

private theorem root088_m3_q2F_vlo_009_cell000 :
    qlt (677, 12800) (13689, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (677, 12800) (13689, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell001 :
    qlt (13689, 256000) (6919, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13689, 256000) (6919, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell002 :
    qlt (6919, 128000) (13987, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (6919, 128000) (13987, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell003 :
    qlt (13987, 256000) (1767, 32000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (13987, 256000) (1767, 32000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell004 :
    qlt (1767, 32000) (2857, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1767, 32000) (2857, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell005 :
    qlt (2857, 51200) (7217, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (2857, 51200) (7217, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell006 :
    qlt (7217, 128000) (14583, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7217, 128000) (14583, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell007 :
    qlt (14583, 256000) (3683, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14583, 256000) (3683, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell008 :
    qlt (3683, 64000) (14881, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3683, 64000) (14881, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_009_cell009 :
    qlt (14881, 256000) (1503, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (14881, 256000) (1503, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_009 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_009_b = true := by
  simp only [q2F_vlo_009_b, cellsOK, root088_m3_q2F_vlo_009_cell000.1, root088_m3_q2F_vlo_009_cell000.2, root088_m3_q2F_vlo_009_cell001.1, root088_m3_q2F_vlo_009_cell001.2, root088_m3_q2F_vlo_009_cell002.1, root088_m3_q2F_vlo_009_cell002.2, root088_m3_q2F_vlo_009_cell003.1, root088_m3_q2F_vlo_009_cell003.2, root088_m3_q2F_vlo_009_cell004.1, root088_m3_q2F_vlo_009_cell004.2, root088_m3_q2F_vlo_009_cell005.1, root088_m3_q2F_vlo_009_cell005.2, root088_m3_q2F_vlo_009_cell006.1, root088_m3_q2F_vlo_009_cell006.2, root088_m3_q2F_vlo_009_cell007.1, root088_m3_q2F_vlo_009_cell007.2, root088_m3_q2F_vlo_009_cell008.1, root088_m3_q2F_vlo_009_cell008.2, root088_m3_q2F_vlo_009_cell009.1, root088_m3_q2F_vlo_009_cell009.2, Bool.true_and]

/-- Breakpoints of cells 100..109 of piece `vlo` (q = 2). -/
def q2F_vlo_010_b : List QF := [
  (1503, 25600), (15179, 256000), (479, 8000), (15477, 256000),
  (7813, 128000), (631, 10240), (3981, 64000), (16073, 256000),
  (8111, 128000), (16371, 256000), (413, 6400)]

private theorem root088_m3_q2F_vlo_010_cell000 :
    qlt (1503, 25600) (15179, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1503, 25600) (15179, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell001 :
    qlt (15179, 256000) (479, 8000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15179, 256000) (479, 8000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell002 :
    qlt (479, 8000) (15477, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (479, 8000) (15477, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell003 :
    qlt (15477, 256000) (7813, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (15477, 256000) (7813, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell004 :
    qlt (7813, 128000) (631, 10240) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (7813, 128000) (631, 10240)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell005 :
    qlt (631, 10240) (3981, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (631, 10240) (3981, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell006 :
    qlt (3981, 64000) (16073, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3981, 64000) (16073, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell007 :
    qlt (16073, 256000) (8111, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16073, 256000) (8111, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell008 :
    qlt (8111, 128000) (16371, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8111, 128000) (16371, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_010_cell009 :
    qlt (16371, 256000) (413, 6400) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16371, 256000) (413, 6400)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_010 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_010_b = true := by
  simp only [q2F_vlo_010_b, cellsOK, root088_m3_q2F_vlo_010_cell000.1, root088_m3_q2F_vlo_010_cell000.2, root088_m3_q2F_vlo_010_cell001.1, root088_m3_q2F_vlo_010_cell001.2, root088_m3_q2F_vlo_010_cell002.1, root088_m3_q2F_vlo_010_cell002.2, root088_m3_q2F_vlo_010_cell003.1, root088_m3_q2F_vlo_010_cell003.2, root088_m3_q2F_vlo_010_cell004.1, root088_m3_q2F_vlo_010_cell004.2, root088_m3_q2F_vlo_010_cell005.1, root088_m3_q2F_vlo_010_cell005.2, root088_m3_q2F_vlo_010_cell006.1, root088_m3_q2F_vlo_010_cell006.2, root088_m3_q2F_vlo_010_cell007.1, root088_m3_q2F_vlo_010_cell007.2, root088_m3_q2F_vlo_010_cell008.1, root088_m3_q2F_vlo_010_cell008.2, root088_m3_q2F_vlo_010_cell009.1, root088_m3_q2F_vlo_010_cell009.2, Bool.true_and]

/-- Breakpoints of cells 110..119 of piece `vlo` (q = 2). -/
def q2F_vlo_011_b : List QF := [
  (413, 6400), (16669, 256000), (8409, 128000), (16967, 256000),
  (4279, 64000), (3453, 51200), (8707, 128000), (17563, 256000),
  (1107, 16000), (17861, 256000), (1801, 25600)]

private theorem root088_m3_q2F_vlo_011_cell000 :
    qlt (413, 6400) (16669, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (413, 6400) (16669, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell001 :
    qlt (16669, 256000) (8409, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16669, 256000) (8409, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell002 :
    qlt (8409, 128000) (16967, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8409, 128000) (16967, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell003 :
    qlt (16967, 256000) (4279, 64000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (16967, 256000) (4279, 64000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell004 :
    qlt (4279, 64000) (3453, 51200) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (4279, 64000) (3453, 51200)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell005 :
    qlt (3453, 51200) (8707, 128000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (3453, 51200) (8707, 128000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell006 :
    qlt (8707, 128000) (17563, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (8707, 128000) (17563, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell007 :
    qlt (17563, 256000) (1107, 16000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17563, 256000) (1107, 16000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell008 :
    qlt (1107, 16000) (17861, 256000) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (1107, 16000) (17861, 256000)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q2F_vlo_011_cell009 :
    qlt (17861, 256000) (1801, 25600) = true ∧ hiLt ((fieldUB q2D 2 vLogRF .vlo) (17861, 256000) (1801, 25600)) (kvQ 2) = true :=
  cell_of_fast (by decide +kernel)

/-- 10 cells, about 2320 transcendental evaluations (field mode). -/
theorem q2F_vlo_011 :
    cellsOK (fieldUB q2D 2 vLogRF .vlo) (kvQ 2) q2F_vlo_011_b = true := by
  simp only [q2F_vlo_011_b, cellsOK, root088_m3_q2F_vlo_011_cell000.1, root088_m3_q2F_vlo_011_cell000.2, root088_m3_q2F_vlo_011_cell001.1, root088_m3_q2F_vlo_011_cell001.2, root088_m3_q2F_vlo_011_cell002.1, root088_m3_q2F_vlo_011_cell002.2, root088_m3_q2F_vlo_011_cell003.1, root088_m3_q2F_vlo_011_cell003.2, root088_m3_q2F_vlo_011_cell004.1, root088_m3_q2F_vlo_011_cell004.2, root088_m3_q2F_vlo_011_cell005.1, root088_m3_q2F_vlo_011_cell005.2, root088_m3_q2F_vlo_011_cell006.1, root088_m3_q2F_vlo_011_cell006.2, root088_m3_q2F_vlo_011_cell007.1, root088_m3_q2F_vlo_011_cell007.2, root088_m3_q2F_vlo_011_cell008.1, root088_m3_q2F_vlo_011_cell008.2, root088_m3_q2F_vlo_011_cell009.1, root088_m3_q2F_vlo_011_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
