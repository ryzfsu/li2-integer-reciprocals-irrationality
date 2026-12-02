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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R003

open IK

private theorem root088_m3_q6F_zneg_039_cell000 :
    qlt (-20163, 5120) (-2517, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20163, 5120) (-2517, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell001 :
    qlt (-2517, 640) (-20109, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2517, 640) (-20109, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell002 :
    qlt (-20109, 5120) (-10041, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20109, 5120) (-10041, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell003 :
    qlt (-10041, 2560) (-4011, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10041, 2560) (-4011, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell004 :
    qlt (-4011, 1024) (-5007, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4011, 1024) (-5007, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell005 :
    qlt (-5007, 1280) (-20001, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5007, 1280) (-20001, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell006 :
    qlt (-20001, 5120) (-9987, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20001, 5120) (-9987, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell007 :
    qlt (-9987, 2560) (-19947, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9987, 2560) (-19947, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell008 :
    qlt (-19947, 5120) (-249, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19947, 5120) (-249, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell009 :
    qlt (-249, 64) (-19893, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-249, 64) (-19893, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell010 :
    qlt (-19893, 5120) (-9933, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19893, 5120) (-9933, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell011 :
    qlt (-9933, 2560) (-19839, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9933, 2560) (-19839, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_039_cell012 :
    qlt (-19839, 5120) (-4953, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19839, 5120) (-4953, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-20163, 5120), (-2517, 640), (-20109, 5120), (-10041, 2560),
  (-4011, 1024), (-5007, 1280), (-20001, 5120), (-9987, 2560),
  (-19947, 5120), (-249, 64), (-19893, 5120), (-9933, 2560),
  (-19839, 5120), (-4953, 1280)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_039_cell000.1, root088_m3_q6F_zneg_039_cell000.2, root088_m3_q6F_zneg_039_cell001.1, root088_m3_q6F_zneg_039_cell001.2, root088_m3_q6F_zneg_039_cell002.1, root088_m3_q6F_zneg_039_cell002.2, root088_m3_q6F_zneg_039_cell003.1, root088_m3_q6F_zneg_039_cell003.2, root088_m3_q6F_zneg_039_cell004.1, root088_m3_q6F_zneg_039_cell004.2, root088_m3_q6F_zneg_039_cell005.1, root088_m3_q6F_zneg_039_cell005.2, root088_m3_q6F_zneg_039_cell006.1, root088_m3_q6F_zneg_039_cell006.2, root088_m3_q6F_zneg_039_cell007.1, root088_m3_q6F_zneg_039_cell007.2, root088_m3_q6F_zneg_039_cell008.1, root088_m3_q6F_zneg_039_cell008.2, root088_m3_q6F_zneg_039_cell009.1, root088_m3_q6F_zneg_039_cell009.2, root088_m3_q6F_zneg_039_cell010.1, root088_m3_q6F_zneg_039_cell010.2, root088_m3_q6F_zneg_039_cell011.1, root088_m3_q6F_zneg_039_cell011.2, root088_m3_q6F_zneg_039_cell012.1, root088_m3_q6F_zneg_039_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R003

end
