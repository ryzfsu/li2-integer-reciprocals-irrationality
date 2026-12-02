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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R003

open IK

private theorem root088_m3_q3F_zneg_003_cell000 :
    qlt (-3819, 1280) (-1527, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3819, 1280) (-1527, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell001 :
    qlt (-1527, 512) (-477, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1527, 512) (-477, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell002 :
    qlt (-477, 160) (-7629, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-477, 160) (-7629, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell003 :
    qlt (-7629, 2560) (-3813, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7629, 2560) (-3813, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell004 :
    qlt (-3813, 1280) (-7623, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3813, 1280) (-7623, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell005 :
    qlt (-7623, 2560) (-381, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7623, 2560) (-381, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell006 :
    qlt (-381, 128) (-7617, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-381, 128) (-7617, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell007 :
    qlt (-7617, 2560) (-3807, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7617, 2560) (-3807, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell008 :
    qlt (-3807, 1280) (-7611, 2560) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-3807, 1280) (-7611, 2560)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell009 :
    qlt (-7611, 2560) (-951, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-7611, 2560) (-951, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell010 :
    qlt (-951, 320) (-1521, 512) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-951, 320) (-1521, 512)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_003_cell011 :
    qlt (-1521, 512) (-3801, 1280) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-1521, 512) (-3801, 1280)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-3819, 1280), (-1527, 512), (-477, 160), (-7629, 2560),
  (-3813, 1280), (-7623, 2560), (-381, 128), (-7617, 2560),
  (-3807, 1280), (-7611, 2560), (-951, 320), (-1521, 512),
  (-3801, 1280)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_003_cell000.1, root088_m3_q3F_zneg_003_cell000.2, root088_m3_q3F_zneg_003_cell001.1, root088_m3_q3F_zneg_003_cell001.2, root088_m3_q3F_zneg_003_cell002.1, root088_m3_q3F_zneg_003_cell002.2, root088_m3_q3F_zneg_003_cell003.1, root088_m3_q3F_zneg_003_cell003.2, root088_m3_q3F_zneg_003_cell004.1, root088_m3_q3F_zneg_003_cell004.2, root088_m3_q3F_zneg_003_cell005.1, root088_m3_q3F_zneg_003_cell005.2, root088_m3_q3F_zneg_003_cell006.1, root088_m3_q3F_zneg_003_cell006.2, root088_m3_q3F_zneg_003_cell007.1, root088_m3_q3F_zneg_003_cell007.2, root088_m3_q3F_zneg_003_cell008.1, root088_m3_q3F_zneg_003_cell008.2, root088_m3_q3F_zneg_003_cell009.1, root088_m3_q3F_zneg_003_cell009.2, root088_m3_q3F_zneg_003_cell010.1, root088_m3_q3F_zneg_003_cell010.2, root088_m3_q3F_zneg_003_cell011.1, root088_m3_q3F_zneg_003_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg00R003

end
