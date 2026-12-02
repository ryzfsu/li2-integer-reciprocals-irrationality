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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R004

open IK

private theorem root088_m3_q6F_zneg_076_cell000 :
    qlt (-897, 640) (-7149, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-897, 640) (-7149, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell001 :
    qlt (-7149, 5120) (-3561, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7149, 5120) (-3561, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell002 :
    qlt (-3561, 2560) (-1419, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3561, 2560) (-1419, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell003 :
    qlt (-1419, 1024) (-1767, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1419, 1024) (-1767, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell004 :
    qlt (-1767, 1280) (-7041, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1767, 1280) (-7041, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell005 :
    qlt (-7041, 5120) (-3507, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7041, 5120) (-3507, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell006 :
    qlt (-3507, 2560) (-6987, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3507, 2560) (-6987, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell007 :
    qlt (-6987, 5120) (-87, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6987, 5120) (-87, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell008 :
    qlt (-87, 64) (-6933, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-87, 64) (-6933, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell009 :
    qlt (-6933, 5120) (-3453, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6933, 5120) (-3453, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell010 :
    qlt (-3453, 2560) (-6879, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3453, 2560) (-6879, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell011 :
    qlt (-6879, 5120) (-1713, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6879, 5120) (-1713, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_076_cell012 :
    qlt (-1713, 1280) (-1365, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1713, 1280) (-1365, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-897, 640), (-7149, 5120), (-3561, 2560), (-1419, 1024),
  (-1767, 1280), (-7041, 5120), (-3507, 2560), (-6987, 5120),
  (-87, 64), (-6933, 5120), (-3453, 2560), (-6879, 5120),
  (-1713, 1280), (-1365, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_076_cell000.1, root088_m3_q6F_zneg_076_cell000.2, root088_m3_q6F_zneg_076_cell001.1, root088_m3_q6F_zneg_076_cell001.2, root088_m3_q6F_zneg_076_cell002.1, root088_m3_q6F_zneg_076_cell002.2, root088_m3_q6F_zneg_076_cell003.1, root088_m3_q6F_zneg_076_cell003.2, root088_m3_q6F_zneg_076_cell004.1, root088_m3_q6F_zneg_076_cell004.2, root088_m3_q6F_zneg_076_cell005.1, root088_m3_q6F_zneg_076_cell005.2, root088_m3_q6F_zneg_076_cell006.1, root088_m3_q6F_zneg_076_cell006.2, root088_m3_q6F_zneg_076_cell007.1, root088_m3_q6F_zneg_076_cell007.2, root088_m3_q6F_zneg_076_cell008.1, root088_m3_q6F_zneg_076_cell008.2, root088_m3_q6F_zneg_076_cell009.1, root088_m3_q6F_zneg_076_cell009.2, root088_m3_q6F_zneg_076_cell010.1, root088_m3_q6F_zneg_076_cell010.2, root088_m3_q6F_zneg_076_cell011.1, root088_m3_q6F_zneg_076_cell011.2, root088_m3_q6F_zneg_076_cell012.1, root088_m3_q6F_zneg_076_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R004

end
