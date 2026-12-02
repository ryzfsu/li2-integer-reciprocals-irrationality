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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R003

open IK

private theorem root088_m3_q6F_zneg_009_cell000 :
    qlt (-59307, 10240) (-741, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59307, 10240) (-741, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell001 :
    qlt (-741, 128) (-59253, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-741, 128) (-59253, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell002 :
    qlt (-59253, 10240) (-29613, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59253, 10240) (-29613, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell003 :
    qlt (-29613, 5120) (-59199, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29613, 5120) (-59199, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell004 :
    qlt (-59199, 10240) (-14793, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59199, 10240) (-14793, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell005 :
    qlt (-14793, 2560) (-11829, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14793, 2560) (-11829, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell006 :
    qlt (-11829, 2048) (-29559, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11829, 2048) (-29559, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell007 :
    qlt (-29559, 5120) (-59091, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-29559, 5120) (-59091, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell008 :
    qlt (-59091, 10240) (-7383, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59091, 10240) (-7383, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell009 :
    qlt (-7383, 1280) (-59037, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7383, 1280) (-59037, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell010 :
    qlt (-59037, 10240) (-5901, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-59037, 10240) (-5901, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell011 :
    qlt (-5901, 1024) (-58983, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5901, 1024) (-58983, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_009_cell012 :
    qlt (-58983, 10240) (-14739, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-58983, 10240) (-14739, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-59307, 10240), (-741, 128), (-59253, 10240), (-29613, 5120),
  (-59199, 10240), (-14793, 2560), (-11829, 2048), (-29559, 5120),
  (-59091, 10240), (-7383, 1280), (-59037, 10240), (-5901, 1024),
  (-58983, 10240), (-14739, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_009_cell000.1, root088_m3_q6F_zneg_009_cell000.2, root088_m3_q6F_zneg_009_cell001.1, root088_m3_q6F_zneg_009_cell001.2, root088_m3_q6F_zneg_009_cell002.1, root088_m3_q6F_zneg_009_cell002.2, root088_m3_q6F_zneg_009_cell003.1, root088_m3_q6F_zneg_009_cell003.2, root088_m3_q6F_zneg_009_cell004.1, root088_m3_q6F_zneg_009_cell004.2, root088_m3_q6F_zneg_009_cell005.1, root088_m3_q6F_zneg_009_cell005.2, root088_m3_q6F_zneg_009_cell006.1, root088_m3_q6F_zneg_009_cell006.2, root088_m3_q6F_zneg_009_cell007.1, root088_m3_q6F_zneg_009_cell007.2, root088_m3_q6F_zneg_009_cell008.1, root088_m3_q6F_zneg_009_cell008.2, root088_m3_q6F_zneg_009_cell009.1, root088_m3_q6F_zneg_009_cell009.2, root088_m3_q6F_zneg_009_cell010.1, root088_m3_q6F_zneg_009_cell010.2, root088_m3_q6F_zneg_009_cell011.1, root088_m3_q6F_zneg_009_cell011.2, root088_m3_q6F_zneg_009_cell012.1, root088_m3_q6F_zneg_009_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg01R003

end
