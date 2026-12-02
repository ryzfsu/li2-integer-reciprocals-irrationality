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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R000

open IK

private theorem root088_m3_q3F_zneg_000_cell000 :
    qlt (-3, 1) (-61437, 20480) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3, 1) (-61437, 20480)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell001 :
    qlt (-61437, 20480) (-30717, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-61437, 20480) (-30717, 10240)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell002 :
    qlt (-30717, 10240) (-15357, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-30717, 10240) (-15357, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell003 :
    qlt (-15357, 5120) (-30711, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15357, 5120) (-30711, 10240)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell004 :
    qlt (-30711, 10240) (-7677, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-30711, 10240) (-7677, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell005 :
    qlt (-7677, 2560) (-6141, 2048) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7677, 2560) (-6141, 2048)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell006 :
    qlt (-6141, 2048) (-15351, 5120) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-6141, 2048) (-15351, 5120)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell007 :
    qlt (-15351, 5120) (-30699, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-15351, 5120) (-30699, 10240)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell008 :
    qlt (-30699, 10240) (-3837, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-30699, 10240) (-3837, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell009 :
    qlt (-3837, 1280) (-30693, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3837, 1280) (-30693, 10240)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell010 :
    qlt (-30693, 10240) (-3069, 1024) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-30693, 10240) (-3069, 1024)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_000_cell011 :
    qlt (-3069, 1024) (-30687, 10240) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3069, 1024) (-30687, 10240)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3, 1), (-61437, 20480), (-30717, 10240), (-15357, 5120),
  (-30711, 10240), (-7677, 2560), (-6141, 2048), (-15351, 5120),
  (-30699, 10240), (-3837, 1280), (-30693, 10240), (-3069, 1024),
  (-30687, 10240)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_000_cell000.1, root088_m3_q3F_zneg_000_cell000.2, root088_m3_q3F_zneg_000_cell001.1, root088_m3_q3F_zneg_000_cell001.2, root088_m3_q3F_zneg_000_cell002.1, root088_m3_q3F_zneg_000_cell002.2, root088_m3_q3F_zneg_000_cell003.1, root088_m3_q3F_zneg_000_cell003.2, root088_m3_q3F_zneg_000_cell004.1, root088_m3_q3F_zneg_000_cell004.2, root088_m3_q3F_zneg_000_cell005.1, root088_m3_q3F_zneg_000_cell005.2, root088_m3_q3F_zneg_000_cell006.1, root088_m3_q3F_zneg_000_cell006.2, root088_m3_q3F_zneg_000_cell007.1, root088_m3_q3F_zneg_000_cell007.2, root088_m3_q3F_zneg_000_cell008.1, root088_m3_q3F_zneg_000_cell008.2, root088_m3_q3F_zneg_000_cell009.1, root088_m3_q3F_zneg_000_cell009.2, root088_m3_q3F_zneg_000_cell010.1, root088_m3_q3F_zneg_000_cell010.2, root088_m3_q3F_zneg_000_cell011.1, root088_m3_q3F_zneg_000_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R000

end
