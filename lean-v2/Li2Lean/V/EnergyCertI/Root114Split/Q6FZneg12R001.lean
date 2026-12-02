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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R001

open IK

private theorem root088_m3_q6F_zneg_073_cell000 :
    qlt (-8229, 5120) (-4101, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8229, 5120) (-4101, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell001 :
    qlt (-4101, 2560) (-1635, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4101, 2560) (-1635, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell002 :
    qlt (-1635, 1024) (-2037, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1635, 1024) (-2037, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell003 :
    qlt (-2037, 1280) (-8121, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2037, 1280) (-8121, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell004 :
    qlt (-8121, 5120) (-4047, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8121, 5120) (-4047, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell005 :
    qlt (-4047, 2560) (-8067, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4047, 2560) (-8067, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell006 :
    qlt (-8067, 5120) (-201, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8067, 5120) (-201, 128)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell007 :
    qlt (-201, 128) (-8013, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-201, 128) (-8013, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell008 :
    qlt (-8013, 5120) (-3993, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-8013, 5120) (-3993, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell009 :
    qlt (-3993, 2560) (-7959, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3993, 2560) (-7959, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell010 :
    qlt (-7959, 5120) (-1983, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7959, 5120) (-1983, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell011 :
    qlt (-1983, 1280) (-1581, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1983, 1280) (-1581, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_073_cell012 :
    qlt (-1581, 1024) (-3939, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1581, 1024) (-3939, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-8229, 5120), (-4101, 2560), (-1635, 1024), (-2037, 1280),
  (-8121, 5120), (-4047, 2560), (-8067, 5120), (-201, 128),
  (-8013, 5120), (-3993, 2560), (-7959, 5120), (-1983, 1280),
  (-1581, 1024), (-3939, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_073_cell000.1, root088_m3_q6F_zneg_073_cell000.2, root088_m3_q6F_zneg_073_cell001.1, root088_m3_q6F_zneg_073_cell001.2, root088_m3_q6F_zneg_073_cell002.1, root088_m3_q6F_zneg_073_cell002.2, root088_m3_q6F_zneg_073_cell003.1, root088_m3_q6F_zneg_073_cell003.2, root088_m3_q6F_zneg_073_cell004.1, root088_m3_q6F_zneg_073_cell004.2, root088_m3_q6F_zneg_073_cell005.1, root088_m3_q6F_zneg_073_cell005.2, root088_m3_q6F_zneg_073_cell006.1, root088_m3_q6F_zneg_073_cell006.2, root088_m3_q6F_zneg_073_cell007.1, root088_m3_q6F_zneg_073_cell007.2, root088_m3_q6F_zneg_073_cell008.1, root088_m3_q6F_zneg_073_cell008.2, root088_m3_q6F_zneg_073_cell009.1, root088_m3_q6F_zneg_073_cell009.2, root088_m3_q6F_zneg_073_cell010.1, root088_m3_q6F_zneg_073_cell010.2, root088_m3_q6F_zneg_073_cell011.1, root088_m3_q6F_zneg_073_cell011.2, root088_m3_q6F_zneg_073_cell012.1, root088_m3_q6F_zneg_073_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R001

end
