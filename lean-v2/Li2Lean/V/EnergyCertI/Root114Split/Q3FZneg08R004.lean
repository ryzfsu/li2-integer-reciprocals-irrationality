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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R004

open IK

private theorem root088_m3_q3F_zneg_060_cell000 :
    qlt (-27, 40) (-429, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-27, 40) (-429, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell001 :
    qlt (-429, 640) (-213, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-429, 640) (-213, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell002 :
    qlt (-213, 320) (-423, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-213, 320) (-423, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell003 :
    qlt (-423, 640) (-21, 32) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-423, 640) (-21, 32)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell004 :
    qlt (-21, 32) (-417, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-21, 32) (-417, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell005 :
    qlt (-417, 640) (-207, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-417, 640) (-207, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell006 :
    qlt (-207, 320) (-411, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-207, 320) (-411, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell007 :
    qlt (-411, 640) (-51, 80) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-411, 640) (-51, 80)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell008 :
    qlt (-51, 80) (-81, 128) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-51, 80) (-81, 128)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell009 :
    qlt (-81, 128) (-201, 320) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-81, 128) (-201, 320)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell010 :
    qlt (-201, 320) (-399, 640) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-201, 320) (-399, 640)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_zneg_060_cell011 :
    qlt (-399, 640) (-99, 160) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .zneg) (-399, 640) (-99, 160)) (kzQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .zneg) (kzQ 3) [
  (-27, 40), (-429, 640), (-213, 320), (-423, 640),
  (-21, 32), (-417, 640), (-207, 320), (-411, 640),
  (-51, 80), (-81, 128), (-201, 320), (-399, 640),
  (-99, 160)] = true := by
  simp only [cellsOK, root088_m3_q3F_zneg_060_cell000.1, root088_m3_q3F_zneg_060_cell000.2, root088_m3_q3F_zneg_060_cell001.1, root088_m3_q3F_zneg_060_cell001.2, root088_m3_q3F_zneg_060_cell002.1, root088_m3_q3F_zneg_060_cell002.2, root088_m3_q3F_zneg_060_cell003.1, root088_m3_q3F_zneg_060_cell003.2, root088_m3_q3F_zneg_060_cell004.1, root088_m3_q3F_zneg_060_cell004.2, root088_m3_q3F_zneg_060_cell005.1, root088_m3_q3F_zneg_060_cell005.2, root088_m3_q3F_zneg_060_cell006.1, root088_m3_q3F_zneg_060_cell006.2, root088_m3_q3F_zneg_060_cell007.1, root088_m3_q3F_zneg_060_cell007.2, root088_m3_q3F_zneg_060_cell008.1, root088_m3_q3F_zneg_060_cell008.2, root088_m3_q3F_zneg_060_cell009.1, root088_m3_q3F_zneg_060_cell009.2, root088_m3_q3F_zneg_060_cell010.1, root088_m3_q3F_zneg_060_cell010.2, root088_m3_q3F_zneg_060_cell011.1, root088_m3_q3F_zneg_060_cell011.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FZneg08R004

end
