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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R000

open IK

private theorem root088_m3_q6F_zneg_072_cell000 :
    qlt (-429, 256) (-8553, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-429, 256) (-8553, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell001 :
    qlt (-8553, 5120) (-4263, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8553, 5120) (-4263, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell002 :
    qlt (-4263, 2560) (-8499, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4263, 2560) (-8499, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell003 :
    qlt (-8499, 5120) (-1059, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8499, 5120) (-1059, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell004 :
    qlt (-1059, 640) (-1689, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1059, 640) (-1689, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell005 :
    qlt (-1689, 1024) (-4209, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1689, 1024) (-4209, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell006 :
    qlt (-4209, 2560) (-8391, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4209, 2560) (-8391, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell007 :
    qlt (-8391, 5120) (-2091, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8391, 5120) (-2091, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell008 :
    qlt (-2091, 1280) (-8337, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2091, 1280) (-8337, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell009 :
    qlt (-8337, 5120) (-831, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8337, 5120) (-831, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell010 :
    qlt (-831, 512) (-8283, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-831, 512) (-8283, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell011 :
    qlt (-8283, 5120) (-129, 80) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8283, 5120) (-129, 80)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_072_cell012 :
    qlt (-129, 80) (-8229, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-129, 80) (-8229, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-429, 256), (-8553, 5120), (-4263, 2560), (-8499, 5120),
  (-1059, 640), (-1689, 1024), (-4209, 2560), (-8391, 5120),
  (-2091, 1280), (-8337, 5120), (-831, 512), (-8283, 5120),
  (-129, 80), (-8229, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_072_cell000.1, root088_m3_q6F_zneg_072_cell000.2, root088_m3_q6F_zneg_072_cell001.1, root088_m3_q6F_zneg_072_cell001.2, root088_m3_q6F_zneg_072_cell002.1, root088_m3_q6F_zneg_072_cell002.2, root088_m3_q6F_zneg_072_cell003.1, root088_m3_q6F_zneg_072_cell003.2, root088_m3_q6F_zneg_072_cell004.1, root088_m3_q6F_zneg_072_cell004.2, root088_m3_q6F_zneg_072_cell005.1, root088_m3_q6F_zneg_072_cell005.2, root088_m3_q6F_zneg_072_cell006.1, root088_m3_q6F_zneg_072_cell006.2, root088_m3_q6F_zneg_072_cell007.1, root088_m3_q6F_zneg_072_cell007.2, root088_m3_q6F_zneg_072_cell008.1, root088_m3_q6F_zneg_072_cell008.2, root088_m3_q6F_zneg_072_cell009.1, root088_m3_q6F_zneg_072_cell009.2, root088_m3_q6F_zneg_072_cell010.1, root088_m3_q6F_zneg_072_cell010.2, root088_m3_q6F_zneg_072_cell011.1, root088_m3_q6F_zneg_072_cell011.2, root088_m3_q6F_zneg_072_cell012.1, root088_m3_q6F_zneg_072_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R000

end
