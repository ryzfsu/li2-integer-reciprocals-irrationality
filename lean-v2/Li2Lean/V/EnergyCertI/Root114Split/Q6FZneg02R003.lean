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

public import Li2Lean.V.EnergyCertI.Q6Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R003

open IK

private theorem root088_m3_q6F_zneg_015_cell000 :
    qlt (-28587, 5120) (-357, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28587, 5120) (-357, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell001 :
    qlt (-357, 64) (-28533, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-357, 64) (-28533, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell002 :
    qlt (-28533, 5120) (-14253, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28533, 5120) (-14253, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell003 :
    qlt (-14253, 2560) (-28479, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14253, 2560) (-28479, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell004 :
    qlt (-28479, 5120) (-7113, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28479, 5120) (-7113, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell005 :
    qlt (-7113, 1280) (-5685, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7113, 1280) (-5685, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell006 :
    qlt (-5685, 1024) (-14199, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5685, 1024) (-14199, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell007 :
    qlt (-14199, 2560) (-28371, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14199, 2560) (-28371, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell008 :
    qlt (-28371, 5120) (-3543, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28371, 5120) (-3543, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell009 :
    qlt (-3543, 640) (-28317, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3543, 640) (-28317, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell010 :
    qlt (-28317, 5120) (-2829, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28317, 5120) (-2829, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell011 :
    qlt (-2829, 512) (-28263, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2829, 512) (-28263, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_015_cell012 :
    qlt (-28263, 5120) (-7059, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28263, 5120) (-7059, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-28587, 5120), (-357, 64), (-28533, 5120), (-14253, 2560),
  (-28479, 5120), (-7113, 1280), (-5685, 1024), (-14199, 2560),
  (-28371, 5120), (-3543, 640), (-28317, 5120), (-2829, 512),
  (-28263, 5120), (-7059, 1280)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_015_cell000.1, root088_m3_q6F_zneg_015_cell000.2, root088_m3_q6F_zneg_015_cell001.1, root088_m3_q6F_zneg_015_cell001.2, root088_m3_q6F_zneg_015_cell002.1, root088_m3_q6F_zneg_015_cell002.2, root088_m3_q6F_zneg_015_cell003.1, root088_m3_q6F_zneg_015_cell003.2, root088_m3_q6F_zneg_015_cell004.1, root088_m3_q6F_zneg_015_cell004.2, root088_m3_q6F_zneg_015_cell005.1, root088_m3_q6F_zneg_015_cell005.2, root088_m3_q6F_zneg_015_cell006.1, root088_m3_q6F_zneg_015_cell006.2, root088_m3_q6F_zneg_015_cell007.1, root088_m3_q6F_zneg_015_cell007.2, root088_m3_q6F_zneg_015_cell008.1, root088_m3_q6F_zneg_015_cell008.2, root088_m3_q6F_zneg_015_cell009.1, root088_m3_q6F_zneg_015_cell009.2, root088_m3_q6F_zneg_015_cell010.1, root088_m3_q6F_zneg_015_cell010.2, root088_m3_q6F_zneg_015_cell011.1, root088_m3_q6F_zneg_015_cell011.2, root088_m3_q6F_zneg_015_cell012.1, root088_m3_q6F_zneg_015_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R003

end
