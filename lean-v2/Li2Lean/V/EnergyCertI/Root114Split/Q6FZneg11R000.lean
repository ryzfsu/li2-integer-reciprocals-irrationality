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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R000

open IK

private theorem root088_m3_q6F_zneg_066_cell000 :
    qlt (-5343, 2560) (-10659, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5343, 2560) (-10659, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell001 :
    qlt (-10659, 5120) (-1329, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10659, 5120) (-1329, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell002 :
    qlt (-1329, 640) (-2121, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1329, 640) (-2121, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell003 :
    qlt (-2121, 1024) (-5289, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2121, 1024) (-5289, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell004 :
    qlt (-5289, 2560) (-10551, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5289, 2560) (-10551, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell005 :
    qlt (-10551, 5120) (-2631, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10551, 5120) (-2631, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell006 :
    qlt (-2631, 1280) (-10497, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2631, 1280) (-10497, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell007 :
    qlt (-10497, 5120) (-1047, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10497, 5120) (-1047, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell008 :
    qlt (-1047, 512) (-10443, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1047, 512) (-10443, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell009 :
    qlt (-10443, 5120) (-651, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10443, 5120) (-651, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell010 :
    qlt (-651, 320) (-10389, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-651, 320) (-10389, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell011 :
    qlt (-10389, 5120) (-5181, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10389, 5120) (-5181, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_066_cell012 :
    qlt (-5181, 2560) (-2067, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5181, 2560) (-2067, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-5343, 2560), (-10659, 5120), (-1329, 640), (-2121, 1024),
  (-5289, 2560), (-10551, 5120), (-2631, 1280), (-10497, 5120),
  (-1047, 512), (-10443, 5120), (-651, 320), (-10389, 5120),
  (-5181, 2560), (-2067, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_066_cell000.1, root088_m3_q6F_zneg_066_cell000.2, root088_m3_q6F_zneg_066_cell001.1, root088_m3_q6F_zneg_066_cell001.2, root088_m3_q6F_zneg_066_cell002.1, root088_m3_q6F_zneg_066_cell002.2, root088_m3_q6F_zneg_066_cell003.1, root088_m3_q6F_zneg_066_cell003.2, root088_m3_q6F_zneg_066_cell004.1, root088_m3_q6F_zneg_066_cell004.2, root088_m3_q6F_zneg_066_cell005.1, root088_m3_q6F_zneg_066_cell005.2, root088_m3_q6F_zneg_066_cell006.1, root088_m3_q6F_zneg_066_cell006.2, root088_m3_q6F_zneg_066_cell007.1, root088_m3_q6F_zneg_066_cell007.2, root088_m3_q6F_zneg_066_cell008.1, root088_m3_q6F_zneg_066_cell008.2, root088_m3_q6F_zneg_066_cell009.1, root088_m3_q6F_zneg_066_cell009.2, root088_m3_q6F_zneg_066_cell010.1, root088_m3_q6F_zneg_066_cell010.2, root088_m3_q6F_zneg_066_cell011.1, root088_m3_q6F_zneg_066_cell011.2, root088_m3_q6F_zneg_066_cell012.1, root088_m3_q6F_zneg_066_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R000

end
