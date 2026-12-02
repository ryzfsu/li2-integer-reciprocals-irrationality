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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R000

open IK

private theorem root088_m3_q3F_zneg_007_cell000 :
    qlt (-3747, 1280) (-7491, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3747, 1280) (-7491, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell001 :
    qlt (-7491, 2560) (-117, 40) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7491, 2560) (-117, 40)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell002 :
    qlt (-117, 40) (-1497, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-117, 40) (-1497, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell003 :
    qlt (-1497, 512) (-3741, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1497, 512) (-3741, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell004 :
    qlt (-3741, 1280) (-7479, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3741, 1280) (-7479, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell005 :
    qlt (-7479, 2560) (-1869, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7479, 2560) (-1869, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell006 :
    qlt (-1869, 640) (-7473, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1869, 640) (-7473, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell007 :
    qlt (-7473, 2560) (-747, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7473, 2560) (-747, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell008 :
    qlt (-747, 256) (-7467, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-747, 256) (-7467, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell009 :
    qlt (-7467, 2560) (-933, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7467, 2560) (-933, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell010 :
    qlt (-933, 320) (-7461, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-933, 320) (-7461, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_007_cell011 :
    qlt (-7461, 2560) (-3729, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7461, 2560) (-3729, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3747, 1280), (-7491, 2560), (-117, 40), (-1497, 512),
  (-3741, 1280), (-7479, 2560), (-1869, 640), (-7473, 2560),
  (-747, 256), (-7467, 2560), (-933, 320), (-7461, 2560),
  (-3729, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_007_cell000.1, root088_m3_q3F_zneg_007_cell000.2, root088_m3_q3F_zneg_007_cell001.1, root088_m3_q3F_zneg_007_cell001.2, root088_m3_q3F_zneg_007_cell002.1, root088_m3_q3F_zneg_007_cell002.2, root088_m3_q3F_zneg_007_cell003.1, root088_m3_q3F_zneg_007_cell003.2, root088_m3_q3F_zneg_007_cell004.1, root088_m3_q3F_zneg_007_cell004.2, root088_m3_q3F_zneg_007_cell005.1, root088_m3_q3F_zneg_007_cell005.2, root088_m3_q3F_zneg_007_cell006.1, root088_m3_q3F_zneg_007_cell006.2, root088_m3_q3F_zneg_007_cell007.1, root088_m3_q3F_zneg_007_cell007.2, root088_m3_q3F_zneg_007_cell008.1, root088_m3_q3F_zneg_007_cell008.2, root088_m3_q3F_zneg_007_cell009.1, root088_m3_q3F_zneg_007_cell009.2, root088_m3_q3F_zneg_007_cell010.1, root088_m3_q3F_zneg_007_cell010.2, root088_m3_q3F_zneg_007_cell011.1, root088_m3_q3F_zneg_007_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R000

end
