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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R005

open IK

private theorem root088_m3_q6F_zneg_017_cell000 :
    qlt (-5577, 1024) (-13929, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5577, 1024) (-13929, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell001 :
    qlt (-13929, 2560) (-27831, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13929, 2560) (-27831, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell002 :
    qlt (-27831, 5120) (-6951, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27831, 5120) (-6951, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell003 :
    qlt (-6951, 1280) (-27777, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6951, 1280) (-27777, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell004 :
    qlt (-27777, 5120) (-2775, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27777, 5120) (-2775, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell005 :
    qlt (-2775, 512) (-27723, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2775, 512) (-27723, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell006 :
    qlt (-27723, 5120) (-1731, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27723, 5120) (-1731, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell007 :
    qlt (-1731, 320) (-27669, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1731, 320) (-27669, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell008 :
    qlt (-27669, 5120) (-13821, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27669, 5120) (-13821, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell009 :
    qlt (-13821, 2560) (-5523, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13821, 2560) (-5523, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell010 :
    qlt (-5523, 1024) (-6897, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5523, 1024) (-6897, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell011 :
    qlt (-6897, 1280) (-27561, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6897, 1280) (-27561, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_017_cell012 :
    qlt (-27561, 5120) (-13767, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27561, 5120) (-13767, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-5577, 1024), (-13929, 2560), (-27831, 5120), (-6951, 1280),
  (-27777, 5120), (-2775, 512), (-27723, 5120), (-1731, 320),
  (-27669, 5120), (-13821, 2560), (-5523, 1024), (-6897, 1280),
  (-27561, 5120), (-13767, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_017_cell000.1, root088_m3_q6F_zneg_017_cell000.2, root088_m3_q6F_zneg_017_cell001.1, root088_m3_q6F_zneg_017_cell001.2, root088_m3_q6F_zneg_017_cell002.1, root088_m3_q6F_zneg_017_cell002.2, root088_m3_q6F_zneg_017_cell003.1, root088_m3_q6F_zneg_017_cell003.2, root088_m3_q6F_zneg_017_cell004.1, root088_m3_q6F_zneg_017_cell004.2, root088_m3_q6F_zneg_017_cell005.1, root088_m3_q6F_zneg_017_cell005.2, root088_m3_q6F_zneg_017_cell006.1, root088_m3_q6F_zneg_017_cell006.2, root088_m3_q6F_zneg_017_cell007.1, root088_m3_q6F_zneg_017_cell007.2, root088_m3_q6F_zneg_017_cell008.1, root088_m3_q6F_zneg_017_cell008.2, root088_m3_q6F_zneg_017_cell009.1, root088_m3_q6F_zneg_017_cell009.2, root088_m3_q6F_zneg_017_cell010.1, root088_m3_q6F_zneg_017_cell010.2, root088_m3_q6F_zneg_017_cell011.1, root088_m3_q6F_zneg_017_cell011.2, root088_m3_q6F_zneg_017_cell012.1, root088_m3_q6F_zneg_017_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R005

end
