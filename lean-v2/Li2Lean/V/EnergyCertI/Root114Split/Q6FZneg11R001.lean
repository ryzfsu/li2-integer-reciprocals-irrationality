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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R001

open IK

private theorem root088_m3_q6F_zneg_067_cell000 :
    qlt (-2067, 1024) (-2577, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2067, 1024) (-2577, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell001 :
    qlt (-2577, 1280) (-10281, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2577, 1280) (-10281, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell002 :
    qlt (-10281, 5120) (-5127, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10281, 5120) (-5127, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell003 :
    qlt (-5127, 2560) (-10227, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5127, 2560) (-10227, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell004 :
    qlt (-10227, 5120) (-255, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10227, 5120) (-255, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell005 :
    qlt (-255, 128) (-10173, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-255, 128) (-10173, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell006 :
    qlt (-10173, 5120) (-5073, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10173, 5120) (-5073, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell007 :
    qlt (-5073, 2560) (-10119, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5073, 2560) (-10119, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell008 :
    qlt (-10119, 5120) (-2523, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10119, 5120) (-2523, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell009 :
    qlt (-2523, 1280) (-2013, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2523, 1280) (-2013, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell010 :
    qlt (-2013, 1024) (-5019, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2013, 1024) (-5019, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell011 :
    qlt (-5019, 2560) (-10011, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5019, 2560) (-10011, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_067_cell012 :
    qlt (-10011, 5120) (-39, 20) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-10011, 5120) (-39, 20)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-2067, 1024), (-2577, 1280), (-10281, 5120), (-5127, 2560),
  (-10227, 5120), (-255, 128), (-10173, 5120), (-5073, 2560),
  (-10119, 5120), (-2523, 1280), (-2013, 1024), (-5019, 2560),
  (-10011, 5120), (-39, 20)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_067_cell000.1, root088_m3_q6F_zneg_067_cell000.2, root088_m3_q6F_zneg_067_cell001.1, root088_m3_q6F_zneg_067_cell001.2, root088_m3_q6F_zneg_067_cell002.1, root088_m3_q6F_zneg_067_cell002.2, root088_m3_q6F_zneg_067_cell003.1, root088_m3_q6F_zneg_067_cell003.2, root088_m3_q6F_zneg_067_cell004.1, root088_m3_q6F_zneg_067_cell004.2, root088_m3_q6F_zneg_067_cell005.1, root088_m3_q6F_zneg_067_cell005.2, root088_m3_q6F_zneg_067_cell006.1, root088_m3_q6F_zneg_067_cell006.2, root088_m3_q6F_zneg_067_cell007.1, root088_m3_q6F_zneg_067_cell007.2, root088_m3_q6F_zneg_067_cell008.1, root088_m3_q6F_zneg_067_cell008.2, root088_m3_q6F_zneg_067_cell009.1, root088_m3_q6F_zneg_067_cell009.2, root088_m3_q6F_zneg_067_cell010.1, root088_m3_q6F_zneg_067_cell010.2, root088_m3_q6F_zneg_067_cell011.1, root088_m3_q6F_zneg_067_cell011.2, root088_m3_q6F_zneg_067_cell012.1, root088_m3_q6F_zneg_067_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg11R001

end
