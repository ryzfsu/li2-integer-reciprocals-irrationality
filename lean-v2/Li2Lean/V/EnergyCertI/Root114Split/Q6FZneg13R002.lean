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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg13R002

open IK

private theorem root088_m3_q6F_zneg_080_cell000 :
    qlt (-1443, 1280) (-1149, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1443, 1280) (-1149, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell001 :
    qlt (-1149, 1024) (-2859, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1149, 1024) (-2859, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell002 :
    qlt (-2859, 2560) (-5691, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2859, 2560) (-5691, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell003 :
    qlt (-5691, 5120) (-177, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5691, 5120) (-177, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell004 :
    qlt (-177, 160) (-5637, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-177, 160) (-5637, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell005 :
    qlt (-5637, 5120) (-561, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5637, 5120) (-561, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell006 :
    qlt (-561, 512) (-5583, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-561, 512) (-5583, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell007 :
    qlt (-5583, 5120) (-1389, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5583, 5120) (-1389, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell008 :
    qlt (-1389, 1280) (-5529, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1389, 1280) (-5529, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell009 :
    qlt (-5529, 5120) (-2751, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5529, 5120) (-2751, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell010 :
    qlt (-2751, 2560) (-1095, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2751, 2560) (-1095, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell011 :
    qlt (-1095, 1024) (-681, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1095, 1024) (-681, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_080_cell012 :
    qlt (-681, 640) (-5421, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-681, 640) (-5421, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-1443, 1280), (-1149, 1024), (-2859, 2560), (-5691, 5120),
  (-177, 160), (-5637, 5120), (-561, 512), (-5583, 5120),
  (-1389, 1280), (-5529, 5120), (-2751, 2560), (-1095, 1024),
  (-681, 640), (-5421, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_080_cell000.1, root088_m3_q6F_zneg_080_cell000.2, root088_m3_q6F_zneg_080_cell001.1, root088_m3_q6F_zneg_080_cell001.2, root088_m3_q6F_zneg_080_cell002.1, root088_m3_q6F_zneg_080_cell002.2, root088_m3_q6F_zneg_080_cell003.1, root088_m3_q6F_zneg_080_cell003.2, root088_m3_q6F_zneg_080_cell004.1, root088_m3_q6F_zneg_080_cell004.2, root088_m3_q6F_zneg_080_cell005.1, root088_m3_q6F_zneg_080_cell005.2, root088_m3_q6F_zneg_080_cell006.1, root088_m3_q6F_zneg_080_cell006.2, root088_m3_q6F_zneg_080_cell007.1, root088_m3_q6F_zneg_080_cell007.2, root088_m3_q6F_zneg_080_cell008.1, root088_m3_q6F_zneg_080_cell008.2, root088_m3_q6F_zneg_080_cell009.1, root088_m3_q6F_zneg_080_cell009.2, root088_m3_q6F_zneg_080_cell010.1, root088_m3_q6F_zneg_080_cell010.2, root088_m3_q6F_zneg_080_cell011.1, root088_m3_q6F_zneg_080_cell011.2, root088_m3_q6F_zneg_080_cell012.1, root088_m3_q6F_zneg_080_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg13R002

end
