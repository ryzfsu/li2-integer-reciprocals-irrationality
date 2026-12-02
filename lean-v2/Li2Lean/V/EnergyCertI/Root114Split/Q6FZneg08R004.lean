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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R004

open IK

private theorem root088_m3_q6F_zneg_052_cell000 :
    qlt (-195, 64) (-15573, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-195, 64) (-15573, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell001 :
    qlt (-15573, 5120) (-7773, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15573, 5120) (-7773, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell002 :
    qlt (-7773, 2560) (-15519, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7773, 2560) (-15519, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell003 :
    qlt (-15519, 5120) (-3873, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15519, 5120) (-3873, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell004 :
    qlt (-3873, 1280) (-3093, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3873, 1280) (-3093, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell005 :
    qlt (-3093, 1024) (-7719, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3093, 1024) (-7719, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell006 :
    qlt (-7719, 2560) (-15411, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7719, 2560) (-15411, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell007 :
    qlt (-15411, 5120) (-1923, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15411, 5120) (-1923, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell008 :
    qlt (-1923, 640) (-15357, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1923, 640) (-15357, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell009 :
    qlt (-15357, 5120) (-1533, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15357, 5120) (-1533, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell010 :
    qlt (-1533, 512) (-15303, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1533, 512) (-15303, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell011 :
    qlt (-15303, 5120) (-3819, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15303, 5120) (-3819, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_052_cell012 :
    qlt (-3819, 1280) (-15249, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3819, 1280) (-15249, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-195, 64), (-15573, 5120), (-7773, 2560), (-15519, 5120),
  (-3873, 1280), (-3093, 1024), (-7719, 2560), (-15411, 5120),
  (-1923, 640), (-15357, 5120), (-1533, 512), (-15303, 5120),
  (-3819, 1280), (-15249, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_052_cell000.1, root088_m3_q6F_zneg_052_cell000.2, root088_m3_q6F_zneg_052_cell001.1, root088_m3_q6F_zneg_052_cell001.2, root088_m3_q6F_zneg_052_cell002.1, root088_m3_q6F_zneg_052_cell002.2, root088_m3_q6F_zneg_052_cell003.1, root088_m3_q6F_zneg_052_cell003.2, root088_m3_q6F_zneg_052_cell004.1, root088_m3_q6F_zneg_052_cell004.2, root088_m3_q6F_zneg_052_cell005.1, root088_m3_q6F_zneg_052_cell005.2, root088_m3_q6F_zneg_052_cell006.1, root088_m3_q6F_zneg_052_cell006.2, root088_m3_q6F_zneg_052_cell007.1, root088_m3_q6F_zneg_052_cell007.2, root088_m3_q6F_zneg_052_cell008.1, root088_m3_q6F_zneg_052_cell008.2, root088_m3_q6F_zneg_052_cell009.1, root088_m3_q6F_zneg_052_cell009.2, root088_m3_q6F_zneg_052_cell010.1, root088_m3_q6F_zneg_052_cell010.2, root088_m3_q6F_zneg_052_cell011.1, root088_m3_q6F_zneg_052_cell011.2, root088_m3_q6F_zneg_052_cell012.1, root088_m3_q6F_zneg_052_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R004

end
