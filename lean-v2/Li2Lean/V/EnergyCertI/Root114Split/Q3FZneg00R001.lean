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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R001

open IK

private theorem root088_m3_q3F_zneg_001_cell000 :
    qlt (-30687, 10240) (-7671, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-30687, 10240) (-7671, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell001 :
    qlt (-7671, 2560) (-30681, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7671, 2560) (-30681, 10240)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell002 :
    qlt (-30681, 10240) (-15339, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-30681, 10240) (-15339, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell003 :
    qlt (-15339, 5120) (-1917, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15339, 5120) (-1917, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell004 :
    qlt (-1917, 640) (-15333, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1917, 640) (-15333, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell005 :
    qlt (-15333, 5120) (-1533, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15333, 5120) (-1533, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell006 :
    qlt (-1533, 512) (-15327, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1533, 512) (-15327, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell007 :
    qlt (-15327, 5120) (-3831, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15327, 5120) (-3831, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell008 :
    qlt (-3831, 1280) (-15321, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3831, 1280) (-15321, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell009 :
    qlt (-15321, 5120) (-7659, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15321, 5120) (-7659, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell010 :
    qlt (-7659, 2560) (-3063, 1024) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7659, 2560) (-3063, 1024)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_001_cell011 :
    qlt (-3063, 1024) (-957, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3063, 1024) (-957, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-30687, 10240), (-7671, 2560), (-30681, 10240), (-15339, 5120),
  (-1917, 640), (-15333, 5120), (-1533, 512), (-15327, 5120),
  (-3831, 1280), (-15321, 5120), (-7659, 2560), (-3063, 1024),
  (-957, 320)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_001_cell000.1, root088_m3_q3F_zneg_001_cell000.2, root088_m3_q3F_zneg_001_cell001.1, root088_m3_q3F_zneg_001_cell001.2, root088_m3_q3F_zneg_001_cell002.1, root088_m3_q3F_zneg_001_cell002.2, root088_m3_q3F_zneg_001_cell003.1, root088_m3_q3F_zneg_001_cell003.2, root088_m3_q3F_zneg_001_cell004.1, root088_m3_q3F_zneg_001_cell004.2, root088_m3_q3F_zneg_001_cell005.1, root088_m3_q3F_zneg_001_cell005.2, root088_m3_q3F_zneg_001_cell006.1, root088_m3_q3F_zneg_001_cell006.2, root088_m3_q3F_zneg_001_cell007.1, root088_m3_q3F_zneg_001_cell007.2, root088_m3_q3F_zneg_001_cell008.1, root088_m3_q3F_zneg_001_cell008.2, root088_m3_q3F_zneg_001_cell009.1, root088_m3_q3F_zneg_001_cell009.2, root088_m3_q3F_zneg_001_cell010.1, root088_m3_q3F_zneg_001_cell010.2, root088_m3_q3F_zneg_001_cell011.1, root088_m3_q3F_zneg_001_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R001

end
