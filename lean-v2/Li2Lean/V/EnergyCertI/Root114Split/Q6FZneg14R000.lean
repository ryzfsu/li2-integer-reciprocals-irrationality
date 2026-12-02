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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R000

open IK

private theorem root088_m3_q6F_zneg_084_cell000 :
    qlt (-273, 320) (-4341, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-273, 320) (-4341, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell001 :
    qlt (-4341, 5120) (-2157, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4341, 5120) (-2157, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell002 :
    qlt (-2157, 2560) (-4287, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2157, 2560) (-4287, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell003 :
    qlt (-4287, 5120) (-213, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4287, 5120) (-213, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell004 :
    qlt (-213, 256) (-4233, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-213, 256) (-4233, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell005 :
    qlt (-4233, 5120) (-2103, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4233, 5120) (-2103, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell006 :
    qlt (-2103, 2560) (-4179, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2103, 2560) (-4179, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell007 :
    qlt (-4179, 5120) (-519, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4179, 5120) (-519, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell008 :
    qlt (-519, 640) (-825, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-519, 640) (-825, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell009 :
    qlt (-825, 1024) (-2049, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-825, 1024) (-2049, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell010 :
    qlt (-2049, 2560) (-4071, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2049, 2560) (-4071, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell011 :
    qlt (-4071, 5120) (-1011, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4071, 5120) (-1011, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_084_cell012 :
    qlt (-1011, 1280) (-4017, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1011, 1280) (-4017, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-273, 320), (-4341, 5120), (-2157, 2560), (-4287, 5120),
  (-213, 256), (-4233, 5120), (-2103, 2560), (-4179, 5120),
  (-519, 640), (-825, 1024), (-2049, 2560), (-4071, 5120),
  (-1011, 1280), (-4017, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_084_cell000.1, root088_m3_q6F_zneg_084_cell000.2, root088_m3_q6F_zneg_084_cell001.1, root088_m3_q6F_zneg_084_cell001.2, root088_m3_q6F_zneg_084_cell002.1, root088_m3_q6F_zneg_084_cell002.2, root088_m3_q6F_zneg_084_cell003.1, root088_m3_q6F_zneg_084_cell003.2, root088_m3_q6F_zneg_084_cell004.1, root088_m3_q6F_zneg_084_cell004.2, root088_m3_q6F_zneg_084_cell005.1, root088_m3_q6F_zneg_084_cell005.2, root088_m3_q6F_zneg_084_cell006.1, root088_m3_q6F_zneg_084_cell006.2, root088_m3_q6F_zneg_084_cell007.1, root088_m3_q6F_zneg_084_cell007.2, root088_m3_q6F_zneg_084_cell008.1, root088_m3_q6F_zneg_084_cell008.2, root088_m3_q6F_zneg_084_cell009.1, root088_m3_q6F_zneg_084_cell009.2, root088_m3_q6F_zneg_084_cell010.1, root088_m3_q6F_zneg_084_cell010.2, root088_m3_q6F_zneg_084_cell011.1, root088_m3_q6F_zneg_084_cell011.2, root088_m3_q6F_zneg_084_cell012.1, root088_m3_q6F_zneg_084_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg14R000

end
