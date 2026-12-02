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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R001

open IK

private theorem root088_m3_q3F_zneg_008_cell000 :
    qlt (-3729, 1280) (-1863, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3729, 1280) (-1863, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell001 :
    qlt (-1863, 640) (-7449, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1863, 640) (-7449, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell002 :
    qlt (-7449, 2560) (-3723, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7449, 2560) (-3723, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell003 :
    qlt (-3723, 1280) (-7443, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3723, 1280) (-7443, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell004 :
    qlt (-7443, 2560) (-93, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7443, 2560) (-93, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell005 :
    qlt (-93, 32) (-7437, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-93, 32) (-7437, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell006 :
    qlt (-7437, 2560) (-3717, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7437, 2560) (-3717, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell007 :
    qlt (-3717, 1280) (-7431, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3717, 1280) (-7431, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell008 :
    qlt (-7431, 2560) (-1857, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7431, 2560) (-1857, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell009 :
    qlt (-1857, 640) (-1485, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1857, 640) (-1485, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell010 :
    qlt (-1485, 512) (-3711, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1485, 512) (-3711, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_008_cell011 :
    qlt (-3711, 1280) (-7419, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3711, 1280) (-7419, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3729, 1280), (-1863, 640), (-7449, 2560), (-3723, 1280),
  (-7443, 2560), (-93, 32), (-7437, 2560), (-3717, 1280),
  (-7431, 2560), (-1857, 640), (-1485, 512), (-3711, 1280),
  (-7419, 2560)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_008_cell000.1, root088_m3_q3F_zneg_008_cell000.2, root088_m3_q3F_zneg_008_cell001.1, root088_m3_q3F_zneg_008_cell001.2, root088_m3_q3F_zneg_008_cell002.1, root088_m3_q3F_zneg_008_cell002.2, root088_m3_q3F_zneg_008_cell003.1, root088_m3_q3F_zneg_008_cell003.2, root088_m3_q3F_zneg_008_cell004.1, root088_m3_q3F_zneg_008_cell004.2, root088_m3_q3F_zneg_008_cell005.1, root088_m3_q3F_zneg_008_cell005.2, root088_m3_q3F_zneg_008_cell006.1, root088_m3_q3F_zneg_008_cell006.2, root088_m3_q3F_zneg_008_cell007.1, root088_m3_q3F_zneg_008_cell007.2, root088_m3_q3F_zneg_008_cell008.1, root088_m3_q3F_zneg_008_cell008.2, root088_m3_q3F_zneg_008_cell009.1, root088_m3_q3F_zneg_008_cell009.2, root088_m3_q3F_zneg_008_cell010.1, root088_m3_q3F_zneg_008_cell010.2, root088_m3_q3F_zneg_008_cell011.1, root088_m3_q3F_zneg_008_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg01R001

end
