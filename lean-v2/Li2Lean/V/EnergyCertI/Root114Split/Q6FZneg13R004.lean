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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg13R004

open IK

private theorem root088_m3_q6F_zneg_082_cell000 :
    qlt (-507, 512) (-5043, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-507, 512) (-5043, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell001 :
    qlt (-5043, 5120) (-627, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5043, 5120) (-627, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell002 :
    qlt (-627, 640) (-4989, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-627, 640) (-4989, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell003 :
    qlt (-4989, 5120) (-2481, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4989, 5120) (-2481, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell004 :
    qlt (-2481, 2560) (-987, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2481, 2560) (-987, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell005 :
    qlt (-987, 1024) (-1227, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-987, 1024) (-1227, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell006 :
    qlt (-1227, 1280) (-4881, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1227, 1280) (-4881, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell007 :
    qlt (-4881, 5120) (-2427, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4881, 5120) (-2427, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell008 :
    qlt (-2427, 2560) (-4827, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2427, 2560) (-4827, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell009 :
    qlt (-4827, 5120) (-15, 16) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4827, 5120) (-15, 16)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell010 :
    qlt (-15, 16) (-4773, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15, 16) (-4773, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell011 :
    qlt (-4773, 5120) (-2373, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4773, 5120) (-2373, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_082_cell012 :
    qlt (-2373, 2560) (-4719, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2373, 2560) (-4719, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-507, 512), (-5043, 5120), (-627, 640), (-4989, 5120),
  (-2481, 2560), (-987, 1024), (-1227, 1280), (-4881, 5120),
  (-2427, 2560), (-4827, 5120), (-15, 16), (-4773, 5120),
  (-2373, 2560), (-4719, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_082_cell000.1, root088_m3_q6F_zneg_082_cell000.2, root088_m3_q6F_zneg_082_cell001.1, root088_m3_q6F_zneg_082_cell001.2, root088_m3_q6F_zneg_082_cell002.1, root088_m3_q6F_zneg_082_cell002.2, root088_m3_q6F_zneg_082_cell003.1, root088_m3_q6F_zneg_082_cell003.2, root088_m3_q6F_zneg_082_cell004.1, root088_m3_q6F_zneg_082_cell004.2, root088_m3_q6F_zneg_082_cell005.1, root088_m3_q6F_zneg_082_cell005.2, root088_m3_q6F_zneg_082_cell006.1, root088_m3_q6F_zneg_082_cell006.2, root088_m3_q6F_zneg_082_cell007.1, root088_m3_q6F_zneg_082_cell007.2, root088_m3_q6F_zneg_082_cell008.1, root088_m3_q6F_zneg_082_cell008.2, root088_m3_q6F_zneg_082_cell009.1, root088_m3_q6F_zneg_082_cell009.2, root088_m3_q6F_zneg_082_cell010.1, root088_m3_q6F_zneg_082_cell010.2, root088_m3_q6F_zneg_082_cell011.1, root088_m3_q6F_zneg_082_cell011.2, root088_m3_q6F_zneg_082_cell012.1, root088_m3_q6F_zneg_082_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg13R004

end
