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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R004

open IK

private theorem root088_m3_q6F_zneg_046_cell000 :
    qlt (-8853, 2560) (-17679, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8853, 2560) (-17679, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell001 :
    qlt (-17679, 5120) (-4413, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17679, 5120) (-4413, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell002 :
    qlt (-4413, 1280) (-3525, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4413, 1280) (-3525, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell003 :
    qlt (-3525, 1024) (-8799, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3525, 1024) (-8799, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell004 :
    qlt (-8799, 2560) (-17571, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8799, 2560) (-17571, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell005 :
    qlt (-17571, 5120) (-2193, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17571, 5120) (-2193, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell006 :
    qlt (-2193, 640) (-17517, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2193, 640) (-17517, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell007 :
    qlt (-17517, 5120) (-1749, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17517, 5120) (-1749, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell008 :
    qlt (-1749, 512) (-17463, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1749, 512) (-17463, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell009 :
    qlt (-17463, 5120) (-4359, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17463, 5120) (-4359, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell010 :
    qlt (-4359, 1280) (-17409, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4359, 1280) (-17409, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell011 :
    qlt (-17409, 5120) (-8691, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-17409, 5120) (-8691, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_046_cell012 :
    qlt (-8691, 2560) (-3471, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8691, 2560) (-3471, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-8853, 2560), (-17679, 5120), (-4413, 1280), (-3525, 1024),
  (-8799, 2560), (-17571, 5120), (-2193, 640), (-17517, 5120),
  (-1749, 512), (-17463, 5120), (-4359, 1280), (-17409, 5120),
  (-8691, 2560), (-3471, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_046_cell000.1, root088_m3_q6F_zneg_046_cell000.2, root088_m3_q6F_zneg_046_cell001.1, root088_m3_q6F_zneg_046_cell001.2, root088_m3_q6F_zneg_046_cell002.1, root088_m3_q6F_zneg_046_cell002.2, root088_m3_q6F_zneg_046_cell003.1, root088_m3_q6F_zneg_046_cell003.2, root088_m3_q6F_zneg_046_cell004.1, root088_m3_q6F_zneg_046_cell004.2, root088_m3_q6F_zneg_046_cell005.1, root088_m3_q6F_zneg_046_cell005.2, root088_m3_q6F_zneg_046_cell006.1, root088_m3_q6F_zneg_046_cell006.2, root088_m3_q6F_zneg_046_cell007.1, root088_m3_q6F_zneg_046_cell007.2, root088_m3_q6F_zneg_046_cell008.1, root088_m3_q6F_zneg_046_cell008.2, root088_m3_q6F_zneg_046_cell009.1, root088_m3_q6F_zneg_046_cell009.2, root088_m3_q6F_zneg_046_cell010.1, root088_m3_q6F_zneg_046_cell010.2, root088_m3_q6F_zneg_046_cell011.1, root088_m3_q6F_zneg_046_cell011.2, root088_m3_q6F_zneg_046_cell012.1, root088_m3_q6F_zneg_046_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R004

end
