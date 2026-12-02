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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R003

open IK

private theorem root088_m3_q6F_zneg_027_cell000 :
    qlt (-4875, 1024) (-6087, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4875, 1024) (-6087, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell001 :
    qlt (-6087, 1280) (-24321, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6087, 1280) (-24321, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell002 :
    qlt (-24321, 5120) (-12147, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24321, 5120) (-12147, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell003 :
    qlt (-12147, 2560) (-24267, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12147, 2560) (-24267, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell004 :
    qlt (-24267, 5120) (-303, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24267, 5120) (-303, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell005 :
    qlt (-303, 64) (-24213, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-303, 64) (-24213, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell006 :
    qlt (-24213, 5120) (-12093, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24213, 5120) (-12093, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell007 :
    qlt (-12093, 2560) (-24159, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12093, 2560) (-24159, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell008 :
    qlt (-24159, 5120) (-6033, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24159, 5120) (-6033, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell009 :
    qlt (-6033, 1280) (-4821, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6033, 1280) (-4821, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell010 :
    qlt (-4821, 1024) (-12039, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4821, 1024) (-12039, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell011 :
    qlt (-12039, 2560) (-24051, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12039, 2560) (-24051, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_027_cell012 :
    qlt (-24051, 5120) (-3003, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24051, 5120) (-3003, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-4875, 1024), (-6087, 1280), (-24321, 5120), (-12147, 2560),
  (-24267, 5120), (-303, 64), (-24213, 5120), (-12093, 2560),
  (-24159, 5120), (-6033, 1280), (-4821, 1024), (-12039, 2560),
  (-24051, 5120), (-3003, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_027_cell000.1, root088_m3_q6F_zneg_027_cell000.2, root088_m3_q6F_zneg_027_cell001.1, root088_m3_q6F_zneg_027_cell001.2, root088_m3_q6F_zneg_027_cell002.1, root088_m3_q6F_zneg_027_cell002.2, root088_m3_q6F_zneg_027_cell003.1, root088_m3_q6F_zneg_027_cell003.2, root088_m3_q6F_zneg_027_cell004.1, root088_m3_q6F_zneg_027_cell004.2, root088_m3_q6F_zneg_027_cell005.1, root088_m3_q6F_zneg_027_cell005.2, root088_m3_q6F_zneg_027_cell006.1, root088_m3_q6F_zneg_027_cell006.2, root088_m3_q6F_zneg_027_cell007.1, root088_m3_q6F_zneg_027_cell007.2, root088_m3_q6F_zneg_027_cell008.1, root088_m3_q6F_zneg_027_cell008.2, root088_m3_q6F_zneg_027_cell009.1, root088_m3_q6F_zneg_027_cell009.2, root088_m3_q6F_zneg_027_cell010.1, root088_m3_q6F_zneg_027_cell010.2, root088_m3_q6F_zneg_027_cell011.1, root088_m3_q6F_zneg_027_cell011.2, root088_m3_q6F_zneg_027_cell012.1, root088_m3_q6F_zneg_027_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R003

end
