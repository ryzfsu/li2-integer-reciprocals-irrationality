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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R005

open IK

private theorem root088_m3_q3F_zneg_005_cell000 :
    qlt (-3783, 1280) (-7563, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3783, 1280) (-7563, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell001 :
    qlt (-7563, 2560) (-189, 64) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7563, 2560) (-189, 64)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell002 :
    qlt (-189, 64) (-7557, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-189, 64) (-7557, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell003 :
    qlt (-7557, 2560) (-3777, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7557, 2560) (-3777, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell004 :
    qlt (-3777, 1280) (-7551, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3777, 1280) (-7551, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell005 :
    qlt (-7551, 2560) (-1887, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7551, 2560) (-1887, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell006 :
    qlt (-1887, 640) (-1509, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1887, 640) (-1509, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell007 :
    qlt (-1509, 512) (-3771, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1509, 512) (-3771, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell008 :
    qlt (-3771, 1280) (-7539, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3771, 1280) (-7539, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell009 :
    qlt (-7539, 2560) (-471, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7539, 2560) (-471, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell010 :
    qlt (-471, 160) (-7533, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-471, 160) (-7533, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_005_cell011 :
    qlt (-7533, 2560) (-753, 256) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7533, 2560) (-753, 256)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3783, 1280), (-7563, 2560), (-189, 64), (-7557, 2560),
  (-3777, 1280), (-7551, 2560), (-1887, 640), (-1509, 512),
  (-3771, 1280), (-7539, 2560), (-471, 160), (-7533, 2560),
  (-753, 256)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_005_cell000.1, root088_m3_q3F_zneg_005_cell000.2, root088_m3_q3F_zneg_005_cell001.1, root088_m3_q3F_zneg_005_cell001.2, root088_m3_q3F_zneg_005_cell002.1, root088_m3_q3F_zneg_005_cell002.2, root088_m3_q3F_zneg_005_cell003.1, root088_m3_q3F_zneg_005_cell003.2, root088_m3_q3F_zneg_005_cell004.1, root088_m3_q3F_zneg_005_cell004.2, root088_m3_q3F_zneg_005_cell005.1, root088_m3_q3F_zneg_005_cell005.2, root088_m3_q3F_zneg_005_cell006.1, root088_m3_q3F_zneg_005_cell006.2, root088_m3_q3F_zneg_005_cell007.1, root088_m3_q3F_zneg_005_cell007.2, root088_m3_q3F_zneg_005_cell008.1, root088_m3_q3F_zneg_005_cell008.2, root088_m3_q3F_zneg_005_cell009.1, root088_m3_q3F_zneg_005_cell009.2, root088_m3_q3F_zneg_005_cell010.1, root088_m3_q3F_zneg_005_cell010.2, root088_m3_q3F_zneg_005_cell011.1, root088_m3_q3F_zneg_005_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R005

end
