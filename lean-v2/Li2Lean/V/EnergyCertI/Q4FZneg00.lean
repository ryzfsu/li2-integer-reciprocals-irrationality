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

/-- Breakpoints of cells 0..11 of piece `zneg` (q = 4). -/
def q4F_zneg_000_b : List QF := [
  (-4, 1), (-327663, 81920), (-163823, 40960), (-81903, 20480),
  (-163789, 40960), (-40943, 10240), (-32751, 8192), (-81869, 20480),
  (-163721, 40960), (-20463, 5120), (-163687, 40960), (-16367, 4096),
  (-163653, 40960)]

private theorem root088_m3_q4F_zneg_000_cell000 :
    qlt (-4, 1) (-327663, 81920) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4, 1) (-327663, 81920)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell001 :
    qlt (-327663, 81920) (-163823, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-327663, 81920) (-163823, 40960)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell002 :
    qlt (-163823, 40960) (-81903, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-163823, 40960) (-81903, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell003 :
    qlt (-81903, 20480) (-163789, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81903, 20480) (-163789, 40960)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell004 :
    qlt (-163789, 40960) (-40943, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-163789, 40960) (-40943, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell005 :
    qlt (-40943, 10240) (-32751, 8192) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40943, 10240) (-32751, 8192)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell006 :
    qlt (-32751, 8192) (-81869, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-32751, 8192) (-81869, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell007 :
    qlt (-81869, 20480) (-163721, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81869, 20480) (-163721, 40960)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell008 :
    qlt (-163721, 40960) (-20463, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-163721, 40960) (-20463, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell009 :
    qlt (-20463, 5120) (-163687, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20463, 5120) (-163687, 40960)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell010 :
    qlt (-163687, 40960) (-16367, 4096) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-163687, 40960) (-16367, 4096)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_000_cell011 :
    qlt (-16367, 4096) (-163653, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16367, 4096) (-163653, 40960)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_000 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_000_b = true := by
  simp only [q4F_zneg_000_b, cellsOK, root088_m3_q4F_zneg_000_cell000.1, root088_m3_q4F_zneg_000_cell000.2, root088_m3_q4F_zneg_000_cell001.1, root088_m3_q4F_zneg_000_cell001.2, root088_m3_q4F_zneg_000_cell002.1, root088_m3_q4F_zneg_000_cell002.2, root088_m3_q4F_zneg_000_cell003.1, root088_m3_q4F_zneg_000_cell003.2, root088_m3_q4F_zneg_000_cell004.1, root088_m3_q4F_zneg_000_cell004.2, root088_m3_q4F_zneg_000_cell005.1, root088_m3_q4F_zneg_000_cell005.2, root088_m3_q4F_zneg_000_cell006.1, root088_m3_q4F_zneg_000_cell006.2, root088_m3_q4F_zneg_000_cell007.1, root088_m3_q4F_zneg_000_cell007.2, root088_m3_q4F_zneg_000_cell008.1, root088_m3_q4F_zneg_000_cell008.2, root088_m3_q4F_zneg_000_cell009.1, root088_m3_q4F_zneg_000_cell009.2, root088_m3_q4F_zneg_000_cell010.1, root088_m3_q4F_zneg_000_cell010.2, root088_m3_q4F_zneg_000_cell011.1, root088_m3_q4F_zneg_000_cell011.2, Bool.true_and]

/-- Breakpoints of cells 12..23 of piece `zneg` (q = 4). -/
def q4F_zneg_001_b : List QF := [
  (-163653, 40960), (-40909, 10240), (-163619, 40960), (-81801, 20480),
  (-32717, 8192), (-10223, 2560), (-81767, 20480), (-8175, 2048),
  (-81733, 20480), (-20429, 5120), (-81699, 20480), (-40841, 10240),
  (-16333, 4096)]

private theorem root088_m3_q4F_zneg_001_cell000 :
    qlt (-163653, 40960) (-40909, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-163653, 40960) (-40909, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell001 :
    qlt (-40909, 10240) (-163619, 40960) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40909, 10240) (-163619, 40960)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell002 :
    qlt (-163619, 40960) (-81801, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-163619, 40960) (-81801, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell003 :
    qlt (-81801, 20480) (-32717, 8192) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81801, 20480) (-32717, 8192)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell004 :
    qlt (-32717, 8192) (-10223, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-32717, 8192) (-10223, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell005 :
    qlt (-10223, 2560) (-81767, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10223, 2560) (-81767, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell006 :
    qlt (-81767, 20480) (-8175, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81767, 20480) (-8175, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell007 :
    qlt (-8175, 2048) (-81733, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8175, 2048) (-81733, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell008 :
    qlt (-81733, 20480) (-20429, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81733, 20480) (-20429, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell009 :
    qlt (-20429, 5120) (-81699, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20429, 5120) (-81699, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell010 :
    qlt (-81699, 20480) (-40841, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81699, 20480) (-40841, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_001_cell011 :
    qlt (-40841, 10240) (-16333, 4096) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40841, 10240) (-16333, 4096)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_001 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_001_b = true := by
  simp only [q4F_zneg_001_b, cellsOK, root088_m3_q4F_zneg_001_cell000.1, root088_m3_q4F_zneg_001_cell000.2, root088_m3_q4F_zneg_001_cell001.1, root088_m3_q4F_zneg_001_cell001.2, root088_m3_q4F_zneg_001_cell002.1, root088_m3_q4F_zneg_001_cell002.2, root088_m3_q4F_zneg_001_cell003.1, root088_m3_q4F_zneg_001_cell003.2, root088_m3_q4F_zneg_001_cell004.1, root088_m3_q4F_zneg_001_cell004.2, root088_m3_q4F_zneg_001_cell005.1, root088_m3_q4F_zneg_001_cell005.2, root088_m3_q4F_zneg_001_cell006.1, root088_m3_q4F_zneg_001_cell006.2, root088_m3_q4F_zneg_001_cell007.1, root088_m3_q4F_zneg_001_cell007.2, root088_m3_q4F_zneg_001_cell008.1, root088_m3_q4F_zneg_001_cell008.2, root088_m3_q4F_zneg_001_cell009.1, root088_m3_q4F_zneg_001_cell009.2, root088_m3_q4F_zneg_001_cell010.1, root088_m3_q4F_zneg_001_cell010.2, root088_m3_q4F_zneg_001_cell011.1, root088_m3_q4F_zneg_001_cell011.2, Bool.true_and]

/-- Breakpoints of cells 24..35 of piece `zneg` (q = 4). -/
def q4F_zneg_002_b : List QF := [
  (-16333, 4096), (-5103, 1280), (-81631, 20480), (-40807, 10240),
  (-81597, 20480), (-4079, 1024), (-81563, 20480), (-40773, 10240),
  (-81529, 20480), (-10189, 2560), (-16299, 4096), (-40739, 10240),
  (-81461, 20480)]

private theorem root088_m3_q4F_zneg_002_cell000 :
    qlt (-16333, 4096) (-5103, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16333, 4096) (-5103, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell001 :
    qlt (-5103, 1280) (-81631, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5103, 1280) (-81631, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell002 :
    qlt (-81631, 20480) (-40807, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81631, 20480) (-40807, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell003 :
    qlt (-40807, 10240) (-81597, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40807, 10240) (-81597, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell004 :
    qlt (-81597, 20480) (-4079, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81597, 20480) (-4079, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell005 :
    qlt (-4079, 1024) (-81563, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4079, 1024) (-81563, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell006 :
    qlt (-81563, 20480) (-40773, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81563, 20480) (-40773, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell007 :
    qlt (-40773, 10240) (-81529, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40773, 10240) (-81529, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell008 :
    qlt (-81529, 20480) (-10189, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81529, 20480) (-10189, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell009 :
    qlt (-10189, 2560) (-16299, 4096) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10189, 2560) (-16299, 4096)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell010 :
    qlt (-16299, 4096) (-40739, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-16299, 4096) (-40739, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_002_cell011 :
    qlt (-40739, 10240) (-81461, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40739, 10240) (-81461, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_002 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_002_b = true := by
  simp only [q4F_zneg_002_b, cellsOK, root088_m3_q4F_zneg_002_cell000.1, root088_m3_q4F_zneg_002_cell000.2, root088_m3_q4F_zneg_002_cell001.1, root088_m3_q4F_zneg_002_cell001.2, root088_m3_q4F_zneg_002_cell002.1, root088_m3_q4F_zneg_002_cell002.2, root088_m3_q4F_zneg_002_cell003.1, root088_m3_q4F_zneg_002_cell003.2, root088_m3_q4F_zneg_002_cell004.1, root088_m3_q4F_zneg_002_cell004.2, root088_m3_q4F_zneg_002_cell005.1, root088_m3_q4F_zneg_002_cell005.2, root088_m3_q4F_zneg_002_cell006.1, root088_m3_q4F_zneg_002_cell006.2, root088_m3_q4F_zneg_002_cell007.1, root088_m3_q4F_zneg_002_cell007.2, root088_m3_q4F_zneg_002_cell008.1, root088_m3_q4F_zneg_002_cell008.2, root088_m3_q4F_zneg_002_cell009.1, root088_m3_q4F_zneg_002_cell009.2, root088_m3_q4F_zneg_002_cell010.1, root088_m3_q4F_zneg_002_cell010.2, root088_m3_q4F_zneg_002_cell011.1, root088_m3_q4F_zneg_002_cell011.2, Bool.true_and]

/-- Breakpoints of cells 36..47 of piece `zneg` (q = 4). -/
def q4F_zneg_003_b : List QF := [
  (-81461, 20480), (-20361, 5120), (-81427, 20480), (-8141, 2048),
  (-2543, 640), (-40671, 10240), (-20327, 5120), (-40637, 10240),
  (-2031, 512), (-40603, 10240), (-20293, 5120), (-40569, 10240),
  (-5069, 1280)]

private theorem root088_m3_q4F_zneg_003_cell000 :
    qlt (-81461, 20480) (-20361, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81461, 20480) (-20361, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell001 :
    qlt (-20361, 5120) (-81427, 20480) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20361, 5120) (-81427, 20480)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell002 :
    qlt (-81427, 20480) (-8141, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-81427, 20480) (-8141, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell003 :
    qlt (-8141, 2048) (-2543, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8141, 2048) (-2543, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell004 :
    qlt (-2543, 640) (-40671, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2543, 640) (-40671, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell005 :
    qlt (-40671, 10240) (-20327, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40671, 10240) (-20327, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell006 :
    qlt (-20327, 5120) (-40637, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20327, 5120) (-40637, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell007 :
    qlt (-40637, 10240) (-2031, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40637, 10240) (-2031, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell008 :
    qlt (-2031, 512) (-40603, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2031, 512) (-40603, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell009 :
    qlt (-40603, 10240) (-20293, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40603, 10240) (-20293, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell010 :
    qlt (-20293, 5120) (-40569, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20293, 5120) (-40569, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_003_cell011 :
    qlt (-40569, 10240) (-5069, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40569, 10240) (-5069, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_003 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_003_b = true := by
  simp only [q4F_zneg_003_b, cellsOK, root088_m3_q4F_zneg_003_cell000.1, root088_m3_q4F_zneg_003_cell000.2, root088_m3_q4F_zneg_003_cell001.1, root088_m3_q4F_zneg_003_cell001.2, root088_m3_q4F_zneg_003_cell002.1, root088_m3_q4F_zneg_003_cell002.2, root088_m3_q4F_zneg_003_cell003.1, root088_m3_q4F_zneg_003_cell003.2, root088_m3_q4F_zneg_003_cell004.1, root088_m3_q4F_zneg_003_cell004.2, root088_m3_q4F_zneg_003_cell005.1, root088_m3_q4F_zneg_003_cell005.2, root088_m3_q4F_zneg_003_cell006.1, root088_m3_q4F_zneg_003_cell006.2, root088_m3_q4F_zneg_003_cell007.1, root088_m3_q4F_zneg_003_cell007.2, root088_m3_q4F_zneg_003_cell008.1, root088_m3_q4F_zneg_003_cell008.2, root088_m3_q4F_zneg_003_cell009.1, root088_m3_q4F_zneg_003_cell009.2, root088_m3_q4F_zneg_003_cell010.1, root088_m3_q4F_zneg_003_cell010.2, root088_m3_q4F_zneg_003_cell011.1, root088_m3_q4F_zneg_003_cell011.2, Bool.true_and]

/-- Breakpoints of cells 48..59 of piece `zneg` (q = 4). -/
def q4F_zneg_004_b : List QF := [
  (-5069, 1280), (-8107, 2048), (-20259, 5120), (-40501, 10240),
  (-10121, 2560), (-40467, 10240), (-4045, 1024), (-40433, 10240),
  (-1263, 320), (-40399, 10240), (-20191, 5120), (-8073, 2048),
  (-10087, 2560)]

private theorem root088_m3_q4F_zneg_004_cell000 :
    qlt (-5069, 1280) (-8107, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5069, 1280) (-8107, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell001 :
    qlt (-8107, 2048) (-20259, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8107, 2048) (-20259, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell002 :
    qlt (-20259, 5120) (-40501, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20259, 5120) (-40501, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell003 :
    qlt (-40501, 10240) (-10121, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40501, 10240) (-10121, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell004 :
    qlt (-10121, 2560) (-40467, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10121, 2560) (-40467, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell005 :
    qlt (-40467, 10240) (-4045, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40467, 10240) (-4045, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell006 :
    qlt (-4045, 1024) (-40433, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4045, 1024) (-40433, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell007 :
    qlt (-40433, 10240) (-1263, 320) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40433, 10240) (-1263, 320)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell008 :
    qlt (-1263, 320) (-40399, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1263, 320) (-40399, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell009 :
    qlt (-40399, 10240) (-20191, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40399, 10240) (-20191, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell010 :
    qlt (-20191, 5120) (-8073, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20191, 5120) (-8073, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_004_cell011 :
    qlt (-8073, 2048) (-10087, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8073, 2048) (-10087, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_004 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_004_b = true := by
  simp only [q4F_zneg_004_b, cellsOK, root088_m3_q4F_zneg_004_cell000.1, root088_m3_q4F_zneg_004_cell000.2, root088_m3_q4F_zneg_004_cell001.1, root088_m3_q4F_zneg_004_cell001.2, root088_m3_q4F_zneg_004_cell002.1, root088_m3_q4F_zneg_004_cell002.2, root088_m3_q4F_zneg_004_cell003.1, root088_m3_q4F_zneg_004_cell003.2, root088_m3_q4F_zneg_004_cell004.1, root088_m3_q4F_zneg_004_cell004.2, root088_m3_q4F_zneg_004_cell005.1, root088_m3_q4F_zneg_004_cell005.2, root088_m3_q4F_zneg_004_cell006.1, root088_m3_q4F_zneg_004_cell006.2, root088_m3_q4F_zneg_004_cell007.1, root088_m3_q4F_zneg_004_cell007.2, root088_m3_q4F_zneg_004_cell008.1, root088_m3_q4F_zneg_004_cell008.2, root088_m3_q4F_zneg_004_cell009.1, root088_m3_q4F_zneg_004_cell009.2, root088_m3_q4F_zneg_004_cell010.1, root088_m3_q4F_zneg_004_cell010.2, root088_m3_q4F_zneg_004_cell011.1, root088_m3_q4F_zneg_004_cell011.2, Bool.true_and]

/-- Breakpoints of cells 60..71 of piece `zneg` (q = 4). -/
def q4F_zneg_005_b : List QF := [
  (-10087, 2560), (-40331, 10240), (-20157, 5120), (-40297, 10240),
  (-1007, 256), (-40263, 10240), (-20123, 5120), (-40229, 10240),
  (-10053, 2560), (-8039, 2048), (-20089, 5120), (-40161, 10240),
  (-2509, 640)]

private theorem root088_m3_q4F_zneg_005_cell000 :
    qlt (-10087, 2560) (-40331, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10087, 2560) (-40331, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell001 :
    qlt (-40331, 10240) (-20157, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40331, 10240) (-20157, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell002 :
    qlt (-20157, 5120) (-40297, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20157, 5120) (-40297, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell003 :
    qlt (-40297, 10240) (-1007, 256) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40297, 10240) (-1007, 256)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell004 :
    qlt (-1007, 256) (-40263, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-1007, 256) (-40263, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell005 :
    qlt (-40263, 10240) (-20123, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40263, 10240) (-20123, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell006 :
    qlt (-20123, 5120) (-40229, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20123, 5120) (-40229, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell007 :
    qlt (-40229, 10240) (-10053, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40229, 10240) (-10053, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell008 :
    qlt (-10053, 2560) (-8039, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10053, 2560) (-8039, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell009 :
    qlt (-8039, 2048) (-20089, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8039, 2048) (-20089, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell010 :
    qlt (-20089, 5120) (-40161, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20089, 5120) (-40161, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_005_cell011 :
    qlt (-40161, 10240) (-2509, 640) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40161, 10240) (-2509, 640)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_005 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_005_b = true := by
  simp only [q4F_zneg_005_b, cellsOK, root088_m3_q4F_zneg_005_cell000.1, root088_m3_q4F_zneg_005_cell000.2, root088_m3_q4F_zneg_005_cell001.1, root088_m3_q4F_zneg_005_cell001.2, root088_m3_q4F_zneg_005_cell002.1, root088_m3_q4F_zneg_005_cell002.2, root088_m3_q4F_zneg_005_cell003.1, root088_m3_q4F_zneg_005_cell003.2, root088_m3_q4F_zneg_005_cell004.1, root088_m3_q4F_zneg_005_cell004.2, root088_m3_q4F_zneg_005_cell005.1, root088_m3_q4F_zneg_005_cell005.2, root088_m3_q4F_zneg_005_cell006.1, root088_m3_q4F_zneg_005_cell006.2, root088_m3_q4F_zneg_005_cell007.1, root088_m3_q4F_zneg_005_cell007.2, root088_m3_q4F_zneg_005_cell008.1, root088_m3_q4F_zneg_005_cell008.2, root088_m3_q4F_zneg_005_cell009.1, root088_m3_q4F_zneg_005_cell009.2, root088_m3_q4F_zneg_005_cell010.1, root088_m3_q4F_zneg_005_cell010.2, root088_m3_q4F_zneg_005_cell011.1, root088_m3_q4F_zneg_005_cell011.2, Bool.true_and]

/-- Breakpoints of cells 72..83 of piece `zneg` (q = 4). -/
def q4F_zneg_006_b : List QF := [
  (-2509, 640), (-40127, 10240), (-4011, 1024), (-40093, 10240),
  (-10019, 2560), (-40059, 10240), (-20021, 5120), (-8005, 2048),
  (-5001, 1280), (-39991, 10240), (-19987, 5120), (-39957, 10240),
  (-1997, 512)]

private theorem root088_m3_q4F_zneg_006_cell000 :
    qlt (-2509, 640) (-40127, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-2509, 640) (-40127, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell001 :
    qlt (-40127, 10240) (-4011, 1024) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40127, 10240) (-4011, 1024)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell002 :
    qlt (-4011, 1024) (-40093, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-4011, 1024) (-40093, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell003 :
    qlt (-40093, 10240) (-10019, 2560) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40093, 10240) (-10019, 2560)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell004 :
    qlt (-10019, 2560) (-40059, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-10019, 2560) (-40059, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell005 :
    qlt (-40059, 10240) (-20021, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-40059, 10240) (-20021, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell006 :
    qlt (-20021, 5120) (-8005, 2048) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-20021, 5120) (-8005, 2048)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell007 :
    qlt (-8005, 2048) (-5001, 1280) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-8005, 2048) (-5001, 1280)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell008 :
    qlt (-5001, 1280) (-39991, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-5001, 1280) (-39991, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell009 :
    qlt (-39991, 10240) (-19987, 5120) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39991, 10240) (-19987, 5120)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell010 :
    qlt (-19987, 5120) (-39957, 10240) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-19987, 5120) (-39957, 10240)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q4F_zneg_006_cell011 :
    qlt (-39957, 10240) (-1997, 512) = true ∧ hiLt ((fieldUB q4D 4 vLogRF .zneg) (-39957, 10240) (-1997, 512)) (kzQ 4) = true :=
  cell_of_fast (by decide +kernel)

/-- 12 cells, about 2232 transcendental evaluations (field mode). -/
theorem q4F_zneg_006 :
    cellsOK (fieldUB q4D 4 vLogRF .zneg) (kzQ 4) q4F_zneg_006_b = true := by
  simp only [q4F_zneg_006_b, cellsOK, root088_m3_q4F_zneg_006_cell000.1, root088_m3_q4F_zneg_006_cell000.2, root088_m3_q4F_zneg_006_cell001.1, root088_m3_q4F_zneg_006_cell001.2, root088_m3_q4F_zneg_006_cell002.1, root088_m3_q4F_zneg_006_cell002.2, root088_m3_q4F_zneg_006_cell003.1, root088_m3_q4F_zneg_006_cell003.2, root088_m3_q4F_zneg_006_cell004.1, root088_m3_q4F_zneg_006_cell004.2, root088_m3_q4F_zneg_006_cell005.1, root088_m3_q4F_zneg_006_cell005.2, root088_m3_q4F_zneg_006_cell006.1, root088_m3_q4F_zneg_006_cell006.2, root088_m3_q4F_zneg_006_cell007.1, root088_m3_q4F_zneg_006_cell007.2, root088_m3_q4F_zneg_006_cell008.1, root088_m3_q4F_zneg_006_cell008.2, root088_m3_q4F_zneg_006_cell009.1, root088_m3_q4F_zneg_006_cell009.2, root088_m3_q4F_zneg_006_cell010.1, root088_m3_q4F_zneg_006_cell010.2, root088_m3_q4F_zneg_006_cell011.1, root088_m3_q4F_zneg_006_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI

end
