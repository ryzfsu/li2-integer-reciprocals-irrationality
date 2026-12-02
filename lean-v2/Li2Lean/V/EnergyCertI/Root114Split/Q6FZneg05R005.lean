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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R005

open IK

private theorem root088_m3_q6F_zneg_035_cell000 :
    qlt (-21567, 5120) (-1077, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21567, 5120) (-1077, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell001 :
    qlt (-1077, 256) (-21513, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1077, 256) (-21513, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell002 :
    qlt (-21513, 5120) (-10743, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21513, 5120) (-10743, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell003 :
    qlt (-10743, 2560) (-21459, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10743, 2560) (-21459, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell004 :
    qlt (-21459, 5120) (-2679, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21459, 5120) (-2679, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell005 :
    qlt (-2679, 640) (-4281, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2679, 640) (-4281, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell006 :
    qlt (-4281, 1024) (-10689, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4281, 1024) (-10689, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell007 :
    qlt (-10689, 2560) (-21351, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10689, 2560) (-21351, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell008 :
    qlt (-21351, 5120) (-5331, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21351, 5120) (-5331, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell009 :
    qlt (-5331, 1280) (-21297, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5331, 1280) (-21297, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell010 :
    qlt (-21297, 5120) (-2127, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21297, 5120) (-2127, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell011 :
    qlt (-2127, 512) (-21243, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2127, 512) (-21243, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_035_cell012 :
    qlt (-21243, 5120) (-663, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-21243, 5120) (-663, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-21567, 5120), (-1077, 256), (-21513, 5120), (-10743, 2560),
  (-21459, 5120), (-2679, 640), (-4281, 1024), (-10689, 2560),
  (-21351, 5120), (-5331, 1280), (-21297, 5120), (-2127, 512),
  (-21243, 5120), (-663, 160)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_035_cell000.1, root088_m3_q6F_zneg_035_cell000.2, root088_m3_q6F_zneg_035_cell001.1, root088_m3_q6F_zneg_035_cell001.2, root088_m3_q6F_zneg_035_cell002.1, root088_m3_q6F_zneg_035_cell002.2, root088_m3_q6F_zneg_035_cell003.1, root088_m3_q6F_zneg_035_cell003.2, root088_m3_q6F_zneg_035_cell004.1, root088_m3_q6F_zneg_035_cell004.2, root088_m3_q6F_zneg_035_cell005.1, root088_m3_q6F_zneg_035_cell005.2, root088_m3_q6F_zneg_035_cell006.1, root088_m3_q6F_zneg_035_cell006.2, root088_m3_q6F_zneg_035_cell007.1, root088_m3_q6F_zneg_035_cell007.2, root088_m3_q6F_zneg_035_cell008.1, root088_m3_q6F_zneg_035_cell008.2, root088_m3_q6F_zneg_035_cell009.1, root088_m3_q6F_zneg_035_cell009.2, root088_m3_q6F_zneg_035_cell010.1, root088_m3_q6F_zneg_035_cell010.2, root088_m3_q6F_zneg_035_cell011.1, root088_m3_q6F_zneg_035_cell011.2, root088_m3_q6F_zneg_035_cell012.1, root088_m3_q6F_zneg_035_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg05R005

end
