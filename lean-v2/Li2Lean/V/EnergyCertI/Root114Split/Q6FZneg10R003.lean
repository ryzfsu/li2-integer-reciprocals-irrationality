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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg10R003

open IK

private theorem root088_m3_q6F_zneg_063_cell000 :
    qlt (-11739, 5120) (-183, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11739, 5120) (-183, 80)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell001 :
    qlt (-183, 80) (-2337, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-183, 80) (-2337, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell002 :
    qlt (-2337, 1024) (-5829, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2337, 1024) (-5829, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell003 :
    qlt (-5829, 2560) (-11631, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5829, 2560) (-11631, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell004 :
    qlt (-11631, 5120) (-2901, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11631, 5120) (-2901, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell005 :
    qlt (-2901, 1280) (-11577, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2901, 1280) (-11577, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell006 :
    qlt (-11577, 5120) (-1155, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11577, 5120) (-1155, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell007 :
    qlt (-1155, 512) (-11523, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1155, 512) (-11523, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell008 :
    qlt (-11523, 5120) (-1437, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11523, 5120) (-1437, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell009 :
    qlt (-1437, 640) (-11469, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1437, 640) (-11469, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell010 :
    qlt (-11469, 5120) (-5721, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11469, 5120) (-5721, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell011 :
    qlt (-5721, 2560) (-2283, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5721, 2560) (-2283, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_063_cell012 :
    qlt (-2283, 1024) (-2847, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2283, 1024) (-2847, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-11739, 5120), (-183, 80), (-2337, 1024), (-5829, 2560),
  (-11631, 5120), (-2901, 1280), (-11577, 5120), (-1155, 512),
  (-11523, 5120), (-1437, 640), (-11469, 5120), (-5721, 2560),
  (-2283, 1024), (-2847, 1280)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_063_cell000.1, root088_m3_q6F_zneg_063_cell000.2, root088_m3_q6F_zneg_063_cell001.1, root088_m3_q6F_zneg_063_cell001.2, root088_m3_q6F_zneg_063_cell002.1, root088_m3_q6F_zneg_063_cell002.2, root088_m3_q6F_zneg_063_cell003.1, root088_m3_q6F_zneg_063_cell003.2, root088_m3_q6F_zneg_063_cell004.1, root088_m3_q6F_zneg_063_cell004.2, root088_m3_q6F_zneg_063_cell005.1, root088_m3_q6F_zneg_063_cell005.2, root088_m3_q6F_zneg_063_cell006.1, root088_m3_q6F_zneg_063_cell006.2, root088_m3_q6F_zneg_063_cell007.1, root088_m3_q6F_zneg_063_cell007.2, root088_m3_q6F_zneg_063_cell008.1, root088_m3_q6F_zneg_063_cell008.2, root088_m3_q6F_zneg_063_cell009.1, root088_m3_q6F_zneg_063_cell009.2, root088_m3_q6F_zneg_063_cell010.1, root088_m3_q6F_zneg_063_cell010.2, root088_m3_q6F_zneg_063_cell011.1, root088_m3_q6F_zneg_063_cell011.2, root088_m3_q6F_zneg_063_cell012.1, root088_m3_q6F_zneg_063_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg10R003

end
