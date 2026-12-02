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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R004

open IK

private theorem root088_m3_q3F_zneg_004_cell000 :
    qlt (-3801, 1280) (-7599, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3801, 1280) (-7599, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell001 :
    qlt (-7599, 2560) (-1899, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7599, 2560) (-1899, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell002 :
    qlt (-1899, 640) (-7593, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1899, 640) (-7593, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell003 :
    qlt (-7593, 2560) (-759, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7593, 2560) (-759, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell004 :
    qlt (-759, 256) (-7587, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-759, 256) (-7587, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell005 :
    qlt (-7587, 2560) (-237, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7587, 2560) (-237, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell006 :
    qlt (-237, 80) (-7581, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-237, 80) (-7581, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell007 :
    qlt (-7581, 2560) (-3789, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7581, 2560) (-3789, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell008 :
    qlt (-3789, 1280) (-1515, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3789, 1280) (-1515, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell009 :
    qlt (-1515, 512) (-1893, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1515, 512) (-1893, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell010 :
    qlt (-1893, 640) (-7569, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1893, 640) (-7569, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_004_cell011 :
    qlt (-7569, 2560) (-3783, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7569, 2560) (-3783, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3801, 1280), (-7599, 2560), (-1899, 640), (-7593, 2560),
  (-759, 256), (-7587, 2560), (-237, 80), (-7581, 2560),
  (-3789, 1280), (-1515, 512), (-1893, 640), (-7569, 2560),
  (-3783, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_004_cell000.1, root088_m3_q3F_zneg_004_cell000.2, root088_m3_q3F_zneg_004_cell001.1, root088_m3_q3F_zneg_004_cell001.2, root088_m3_q3F_zneg_004_cell002.1, root088_m3_q3F_zneg_004_cell002.2, root088_m3_q3F_zneg_004_cell003.1, root088_m3_q3F_zneg_004_cell003.2, root088_m3_q3F_zneg_004_cell004.1, root088_m3_q3F_zneg_004_cell004.2, root088_m3_q3F_zneg_004_cell005.1, root088_m3_q3F_zneg_004_cell005.2, root088_m3_q3F_zneg_004_cell006.1, root088_m3_q3F_zneg_004_cell006.2, root088_m3_q3F_zneg_004_cell007.1, root088_m3_q3F_zneg_004_cell007.2, root088_m3_q3F_zneg_004_cell008.1, root088_m3_q3F_zneg_004_cell008.2, root088_m3_q3F_zneg_004_cell009.1, root088_m3_q3F_zneg_004_cell009.2, root088_m3_q3F_zneg_004_cell010.1, root088_m3_q3F_zneg_004_cell010.2, root088_m3_q3F_zneg_004_cell011.1, root088_m3_q3F_zneg_004_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R004

end
