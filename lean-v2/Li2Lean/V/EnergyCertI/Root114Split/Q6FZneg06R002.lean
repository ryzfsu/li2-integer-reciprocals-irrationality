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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R002

open IK

private theorem root088_m3_q6F_zneg_038_cell000 :
    qlt (-10257, 2560) (-20487, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10257, 2560) (-20487, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell001 :
    qlt (-20487, 5120) (-1023, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20487, 5120) (-1023, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell002 :
    qlt (-1023, 256) (-20433, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1023, 256) (-20433, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell003 :
    qlt (-20433, 5120) (-10203, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20433, 5120) (-10203, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell004 :
    qlt (-10203, 2560) (-20379, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10203, 2560) (-20379, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell005 :
    qlt (-20379, 5120) (-159, 40) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20379, 5120) (-159, 40)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell006 :
    qlt (-159, 40) (-4065, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-159, 40) (-4065, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell007 :
    qlt (-4065, 1024) (-10149, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4065, 1024) (-10149, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell008 :
    qlt (-10149, 2560) (-20271, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10149, 2560) (-20271, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell009 :
    qlt (-20271, 5120) (-5061, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20271, 5120) (-5061, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell010 :
    qlt (-5061, 1280) (-20217, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5061, 1280) (-20217, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell011 :
    qlt (-20217, 5120) (-2019, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-20217, 5120) (-2019, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_038_cell012 :
    qlt (-2019, 512) (-20163, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2019, 512) (-20163, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-10257, 2560), (-20487, 5120), (-1023, 256), (-20433, 5120),
  (-10203, 2560), (-20379, 5120), (-159, 40), (-4065, 1024),
  (-10149, 2560), (-20271, 5120), (-5061, 1280), (-20217, 5120),
  (-2019, 512), (-20163, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_038_cell000.1, root088_m3_q6F_zneg_038_cell000.2, root088_m3_q6F_zneg_038_cell001.1, root088_m3_q6F_zneg_038_cell001.2, root088_m3_q6F_zneg_038_cell002.1, root088_m3_q6F_zneg_038_cell002.2, root088_m3_q6F_zneg_038_cell003.1, root088_m3_q6F_zneg_038_cell003.2, root088_m3_q6F_zneg_038_cell004.1, root088_m3_q6F_zneg_038_cell004.2, root088_m3_q6F_zneg_038_cell005.1, root088_m3_q6F_zneg_038_cell005.2, root088_m3_q6F_zneg_038_cell006.1, root088_m3_q6F_zneg_038_cell006.2, root088_m3_q6F_zneg_038_cell007.1, root088_m3_q6F_zneg_038_cell007.2, root088_m3_q6F_zneg_038_cell008.1, root088_m3_q6F_zneg_038_cell008.2, root088_m3_q6F_zneg_038_cell009.1, root088_m3_q6F_zneg_038_cell009.2, root088_m3_q6F_zneg_038_cell010.1, root088_m3_q6F_zneg_038_cell010.2, root088_m3_q6F_zneg_038_cell011.1, root088_m3_q6F_zneg_038_cell011.2, root088_m3_q6F_zneg_038_cell012.1, root088_m3_q6F_zneg_038_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R002

end
