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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R005

open IK

private theorem root088_m3_q6F_zneg_041_cell000 :
    qlt (-19461, 5120) (-9717, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19461, 5120) (-9717, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell001 :
    qlt (-9717, 2560) (-19407, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9717, 2560) (-19407, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell002 :
    qlt (-19407, 5120) (-969, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19407, 5120) (-969, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell003 :
    qlt (-969, 256) (-19353, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-969, 256) (-19353, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell004 :
    qlt (-19353, 5120) (-9663, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19353, 5120) (-9663, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell005 :
    qlt (-9663, 2560) (-19299, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9663, 2560) (-19299, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell006 :
    qlt (-19299, 5120) (-2409, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19299, 5120) (-2409, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell007 :
    qlt (-2409, 640) (-3849, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2409, 640) (-3849, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell008 :
    qlt (-3849, 1024) (-9609, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3849, 1024) (-9609, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell009 :
    qlt (-9609, 2560) (-19191, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9609, 2560) (-19191, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell010 :
    qlt (-19191, 5120) (-4791, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19191, 5120) (-4791, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell011 :
    qlt (-4791, 1280) (-19137, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4791, 1280) (-19137, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_041_cell012 :
    qlt (-19137, 5120) (-1911, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-19137, 5120) (-1911, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-19461, 5120), (-9717, 2560), (-19407, 5120), (-969, 256),
  (-19353, 5120), (-9663, 2560), (-19299, 5120), (-2409, 640),
  (-3849, 1024), (-9609, 2560), (-19191, 5120), (-4791, 1280),
  (-19137, 5120), (-1911, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_041_cell000.1, root088_m3_q6F_zneg_041_cell000.2, root088_m3_q6F_zneg_041_cell001.1, root088_m3_q6F_zneg_041_cell001.2, root088_m3_q6F_zneg_041_cell002.1, root088_m3_q6F_zneg_041_cell002.2, root088_m3_q6F_zneg_041_cell003.1, root088_m3_q6F_zneg_041_cell003.2, root088_m3_q6F_zneg_041_cell004.1, root088_m3_q6F_zneg_041_cell004.2, root088_m3_q6F_zneg_041_cell005.1, root088_m3_q6F_zneg_041_cell005.2, root088_m3_q6F_zneg_041_cell006.1, root088_m3_q6F_zneg_041_cell006.2, root088_m3_q6F_zneg_041_cell007.1, root088_m3_q6F_zneg_041_cell007.2, root088_m3_q6F_zneg_041_cell008.1, root088_m3_q6F_zneg_041_cell008.2, root088_m3_q6F_zneg_041_cell009.1, root088_m3_q6F_zneg_041_cell009.2, root088_m3_q6F_zneg_041_cell010.1, root088_m3_q6F_zneg_041_cell010.2, root088_m3_q6F_zneg_041_cell011.1, root088_m3_q6F_zneg_041_cell011.2, root088_m3_q6F_zneg_041_cell012.1, root088_m3_q6F_zneg_041_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg06R005

end
