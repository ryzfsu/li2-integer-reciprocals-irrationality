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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R003

open IK

private theorem root088_m3_q6F_zneg_033_cell000 :
    qlt (-22269, 5120) (-11121, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22269, 5120) (-11121, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell001 :
    qlt (-11121, 2560) (-4443, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11121, 2560) (-4443, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell002 :
    qlt (-4443, 1024) (-5547, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4443, 1024) (-5547, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell003 :
    qlt (-5547, 1280) (-22161, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5547, 1280) (-22161, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell004 :
    qlt (-22161, 5120) (-11067, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22161, 5120) (-11067, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell005 :
    qlt (-11067, 2560) (-22107, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11067, 2560) (-22107, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell006 :
    qlt (-22107, 5120) (-69, 16) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22107, 5120) (-69, 16)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell007 :
    qlt (-69, 16) (-22053, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-69, 16) (-22053, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell008 :
    qlt (-22053, 5120) (-11013, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-22053, 5120) (-11013, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell009 :
    qlt (-11013, 2560) (-21999, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11013, 2560) (-21999, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell010 :
    qlt (-21999, 5120) (-5493, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21999, 5120) (-5493, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell011 :
    qlt (-5493, 1280) (-4389, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5493, 1280) (-4389, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_033_cell012 :
    qlt (-4389, 1024) (-10959, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4389, 1024) (-10959, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-22269, 5120), (-11121, 2560), (-4443, 1024), (-5547, 1280),
  (-22161, 5120), (-11067, 2560), (-22107, 5120), (-69, 16),
  (-22053, 5120), (-11013, 2560), (-21999, 5120), (-5493, 1280),
  (-4389, 1024), (-10959, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_033_cell000.1, root088_m3_q6F_zneg_033_cell000.2, root088_m3_q6F_zneg_033_cell001.1, root088_m3_q6F_zneg_033_cell001.2, root088_m3_q6F_zneg_033_cell002.1, root088_m3_q6F_zneg_033_cell002.2, root088_m3_q6F_zneg_033_cell003.1, root088_m3_q6F_zneg_033_cell003.2, root088_m3_q6F_zneg_033_cell004.1, root088_m3_q6F_zneg_033_cell004.2, root088_m3_q6F_zneg_033_cell005.1, root088_m3_q6F_zneg_033_cell005.2, root088_m3_q6F_zneg_033_cell006.1, root088_m3_q6F_zneg_033_cell006.2, root088_m3_q6F_zneg_033_cell007.1, root088_m3_q6F_zneg_033_cell007.2, root088_m3_q6F_zneg_033_cell008.1, root088_m3_q6F_zneg_033_cell008.2, root088_m3_q6F_zneg_033_cell009.1, root088_m3_q6F_zneg_033_cell009.2, root088_m3_q6F_zneg_033_cell010.1, root088_m3_q6F_zneg_033_cell010.2, root088_m3_q6F_zneg_033_cell011.1, root088_m3_q6F_zneg_033_cell011.2, root088_m3_q6F_zneg_033_cell012.1, root088_m3_q6F_zneg_033_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R003

end
