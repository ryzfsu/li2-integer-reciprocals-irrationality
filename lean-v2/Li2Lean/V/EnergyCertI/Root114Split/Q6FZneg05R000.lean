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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R000

open IK

private theorem root088_m3_q6F_zneg_030_cell000 :
    qlt (-11661, 2560) (-4659, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11661, 2560) (-4659, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell001 :
    qlt (-4659, 1024) (-5817, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4659, 1024) (-5817, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell002 :
    qlt (-5817, 1280) (-23241, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5817, 1280) (-23241, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell003 :
    qlt (-23241, 5120) (-11607, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23241, 5120) (-11607, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell004 :
    qlt (-11607, 2560) (-23187, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11607, 2560) (-23187, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell005 :
    qlt (-23187, 5120) (-579, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23187, 5120) (-579, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell006 :
    qlt (-579, 128) (-23133, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-579, 128) (-23133, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell007 :
    qlt (-23133, 5120) (-11553, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23133, 5120) (-11553, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell008 :
    qlt (-11553, 2560) (-23079, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11553, 2560) (-23079, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell009 :
    qlt (-23079, 5120) (-5763, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-23079, 5120) (-5763, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell010 :
    qlt (-5763, 1280) (-4605, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5763, 1280) (-4605, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell011 :
    qlt (-4605, 1024) (-11499, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4605, 1024) (-11499, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_030_cell012 :
    qlt (-11499, 2560) (-22971, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11499, 2560) (-22971, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-11661, 2560), (-4659, 1024), (-5817, 1280), (-23241, 5120),
  (-11607, 2560), (-23187, 5120), (-579, 128), (-23133, 5120),
  (-11553, 2560), (-23079, 5120), (-5763, 1280), (-4605, 1024),
  (-11499, 2560), (-22971, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_030_cell000.1, root088_m3_q6F_zneg_030_cell000.2, root088_m3_q6F_zneg_030_cell001.1, root088_m3_q6F_zneg_030_cell001.2, root088_m3_q6F_zneg_030_cell002.1, root088_m3_q6F_zneg_030_cell002.2, root088_m3_q6F_zneg_030_cell003.1, root088_m3_q6F_zneg_030_cell003.2, root088_m3_q6F_zneg_030_cell004.1, root088_m3_q6F_zneg_030_cell004.2, root088_m3_q6F_zneg_030_cell005.1, root088_m3_q6F_zneg_030_cell005.2, root088_m3_q6F_zneg_030_cell006.1, root088_m3_q6F_zneg_030_cell006.2, root088_m3_q6F_zneg_030_cell007.1, root088_m3_q6F_zneg_030_cell007.2, root088_m3_q6F_zneg_030_cell008.1, root088_m3_q6F_zneg_030_cell008.2, root088_m3_q6F_zneg_030_cell009.1, root088_m3_q6F_zneg_030_cell009.2, root088_m3_q6F_zneg_030_cell010.1, root088_m3_q6F_zneg_030_cell010.2, root088_m3_q6F_zneg_030_cell011.1, root088_m3_q6F_zneg_030_cell011.2, root088_m3_q6F_zneg_030_cell012.1, root088_m3_q6F_zneg_030_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R000

end
