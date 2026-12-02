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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R005

open IK

private theorem root088_m3_q6F_zneg_005_cell000 :
    qlt (-60711, 10240) (-15171, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60711, 10240) (-15171, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell001 :
    qlt (-15171, 2560) (-60657, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15171, 2560) (-60657, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell002 :
    qlt (-60657, 10240) (-6063, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60657, 10240) (-6063, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell003 :
    qlt (-6063, 1024) (-60603, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6063, 1024) (-60603, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell004 :
    qlt (-60603, 10240) (-1893, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60603, 10240) (-1893, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell005 :
    qlt (-1893, 320) (-60549, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1893, 320) (-60549, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell006 :
    qlt (-60549, 10240) (-30261, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60549, 10240) (-30261, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell007 :
    qlt (-30261, 5120) (-12099, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30261, 5120) (-12099, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell008 :
    qlt (-12099, 2048) (-15117, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12099, 2048) (-15117, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell009 :
    qlt (-15117, 2560) (-60441, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15117, 2560) (-60441, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell010 :
    qlt (-60441, 10240) (-30207, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60441, 10240) (-30207, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell011 :
    qlt (-30207, 5120) (-60387, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-30207, 5120) (-60387, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_005_cell012 :
    qlt (-60387, 10240) (-1509, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-60387, 10240) (-1509, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-60711, 10240), (-15171, 2560), (-60657, 10240), (-6063, 1024),
  (-60603, 10240), (-1893, 320), (-60549, 10240), (-30261, 5120),
  (-12099, 2048), (-15117, 2560), (-60441, 10240), (-30207, 5120),
  (-60387, 10240), (-1509, 256)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_005_cell000.1, root088_m3_q6F_zneg_005_cell000.2, root088_m3_q6F_zneg_005_cell001.1, root088_m3_q6F_zneg_005_cell001.2, root088_m3_q6F_zneg_005_cell002.1, root088_m3_q6F_zneg_005_cell002.2, root088_m3_q6F_zneg_005_cell003.1, root088_m3_q6F_zneg_005_cell003.2, root088_m3_q6F_zneg_005_cell004.1, root088_m3_q6F_zneg_005_cell004.2, root088_m3_q6F_zneg_005_cell005.1, root088_m3_q6F_zneg_005_cell005.2, root088_m3_q6F_zneg_005_cell006.1, root088_m3_q6F_zneg_005_cell006.2, root088_m3_q6F_zneg_005_cell007.1, root088_m3_q6F_zneg_005_cell007.2, root088_m3_q6F_zneg_005_cell008.1, root088_m3_q6F_zneg_005_cell008.2, root088_m3_q6F_zneg_005_cell009.1, root088_m3_q6F_zneg_005_cell009.2, root088_m3_q6F_zneg_005_cell010.1, root088_m3_q6F_zneg_005_cell010.2, root088_m3_q6F_zneg_005_cell011.1, root088_m3_q6F_zneg_005_cell011.2, root088_m3_q6F_zneg_005_cell012.1, root088_m3_q6F_zneg_005_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg00R005

end
