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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R003

open IK

private theorem root088_m3_q6F_zneg_075_cell000 :
    qlt (-7527, 5120) (-375, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7527, 5120) (-375, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell001 :
    qlt (-375, 256) (-7473, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-375, 256) (-7473, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell002 :
    qlt (-7473, 5120) (-3723, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7473, 5120) (-3723, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell003 :
    qlt (-3723, 2560) (-7419, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3723, 2560) (-7419, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell004 :
    qlt (-7419, 5120) (-231, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7419, 5120) (-231, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell005 :
    qlt (-231, 160) (-1473, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-231, 160) (-1473, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell006 :
    qlt (-1473, 1024) (-3669, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1473, 1024) (-3669, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell007 :
    qlt (-3669, 2560) (-7311, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3669, 2560) (-7311, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell008 :
    qlt (-7311, 5120) (-1821, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7311, 5120) (-1821, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell009 :
    qlt (-1821, 1280) (-7257, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1821, 1280) (-7257, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell010 :
    qlt (-7257, 5120) (-723, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7257, 5120) (-723, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell011 :
    qlt (-723, 512) (-7203, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-723, 512) (-7203, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_075_cell012 :
    qlt (-7203, 5120) (-897, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7203, 5120) (-897, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-7527, 5120), (-375, 256), (-7473, 5120), (-3723, 2560),
  (-7419, 5120), (-231, 160), (-1473, 1024), (-3669, 2560),
  (-7311, 5120), (-1821, 1280), (-7257, 5120), (-723, 512),
  (-7203, 5120), (-897, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_075_cell000.1, root088_m3_q6F_zneg_075_cell000.2, root088_m3_q6F_zneg_075_cell001.1, root088_m3_q6F_zneg_075_cell001.2, root088_m3_q6F_zneg_075_cell002.1, root088_m3_q6F_zneg_075_cell002.2, root088_m3_q6F_zneg_075_cell003.1, root088_m3_q6F_zneg_075_cell003.2, root088_m3_q6F_zneg_075_cell004.1, root088_m3_q6F_zneg_075_cell004.2, root088_m3_q6F_zneg_075_cell005.1, root088_m3_q6F_zneg_075_cell005.2, root088_m3_q6F_zneg_075_cell006.1, root088_m3_q6F_zneg_075_cell006.2, root088_m3_q6F_zneg_075_cell007.1, root088_m3_q6F_zneg_075_cell007.2, root088_m3_q6F_zneg_075_cell008.1, root088_m3_q6F_zneg_075_cell008.2, root088_m3_q6F_zneg_075_cell009.1, root088_m3_q6F_zneg_075_cell009.2, root088_m3_q6F_zneg_075_cell010.1, root088_m3_q6F_zneg_075_cell010.2, root088_m3_q6F_zneg_075_cell011.1, root088_m3_q6F_zneg_075_cell011.2, root088_m3_q6F_zneg_075_cell012.1, root088_m3_q6F_zneg_075_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R003

end
