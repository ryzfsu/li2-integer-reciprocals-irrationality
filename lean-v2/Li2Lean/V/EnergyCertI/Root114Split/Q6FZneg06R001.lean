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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R001

open IK

private theorem root088_m3_q6F_zneg_037_cell000 :
    qlt (-4173, 1024) (-10419, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4173, 1024) (-10419, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell001 :
    qlt (-10419, 2560) (-20811, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10419, 2560) (-20811, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell002 :
    qlt (-20811, 5120) (-1299, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20811, 5120) (-1299, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell003 :
    qlt (-1299, 320) (-20757, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1299, 320) (-20757, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell004 :
    qlt (-20757, 5120) (-2073, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20757, 5120) (-2073, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell005 :
    qlt (-2073, 512) (-20703, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2073, 512) (-20703, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell006 :
    qlt (-20703, 5120) (-5169, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20703, 5120) (-5169, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell007 :
    qlt (-5169, 1280) (-20649, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5169, 1280) (-20649, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell008 :
    qlt (-20649, 5120) (-10311, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20649, 5120) (-10311, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell009 :
    qlt (-10311, 2560) (-4119, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10311, 2560) (-4119, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell010 :
    qlt (-4119, 1024) (-2571, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4119, 1024) (-2571, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell011 :
    qlt (-2571, 640) (-20541, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2571, 640) (-20541, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_037_cell012 :
    qlt (-20541, 5120) (-10257, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20541, 5120) (-10257, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-4173, 1024), (-10419, 2560), (-20811, 5120), (-1299, 320),
  (-20757, 5120), (-2073, 512), (-20703, 5120), (-5169, 1280),
  (-20649, 5120), (-10311, 2560), (-4119, 1024), (-2571, 640),
  (-20541, 5120), (-10257, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_037_cell000.1, root088_m3_q6F_zneg_037_cell000.2, root088_m3_q6F_zneg_037_cell001.1, root088_m3_q6F_zneg_037_cell001.2, root088_m3_q6F_zneg_037_cell002.1, root088_m3_q6F_zneg_037_cell002.2, root088_m3_q6F_zneg_037_cell003.1, root088_m3_q6F_zneg_037_cell003.2, root088_m3_q6F_zneg_037_cell004.1, root088_m3_q6F_zneg_037_cell004.2, root088_m3_q6F_zneg_037_cell005.1, root088_m3_q6F_zneg_037_cell005.2, root088_m3_q6F_zneg_037_cell006.1, root088_m3_q6F_zneg_037_cell006.2, root088_m3_q6F_zneg_037_cell007.1, root088_m3_q6F_zneg_037_cell007.2, root088_m3_q6F_zneg_037_cell008.1, root088_m3_q6F_zneg_037_cell008.2, root088_m3_q6F_zneg_037_cell009.1, root088_m3_q6F_zneg_037_cell009.2, root088_m3_q6F_zneg_037_cell010.1, root088_m3_q6F_zneg_037_cell010.2, root088_m3_q6F_zneg_037_cell011.1, root088_m3_q6F_zneg_037_cell011.2, root088_m3_q6F_zneg_037_cell012.1, root088_m3_q6F_zneg_037_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R001

end
