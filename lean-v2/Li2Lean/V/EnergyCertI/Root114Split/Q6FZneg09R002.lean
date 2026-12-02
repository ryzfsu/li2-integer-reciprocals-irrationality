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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R002

open IK

private theorem root088_m3_q6F_zneg_056_cell000 :
    qlt (-3549, 1280) (-14169, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3549, 1280) (-14169, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell001 :
    qlt (-14169, 5120) (-7071, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14169, 5120) (-7071, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell002 :
    qlt (-7071, 2560) (-2823, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7071, 2560) (-2823, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell003 :
    qlt (-2823, 1024) (-1761, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2823, 1024) (-1761, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell004 :
    qlt (-1761, 640) (-14061, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1761, 640) (-14061, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell005 :
    qlt (-14061, 5120) (-7017, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14061, 5120) (-7017, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell006 :
    qlt (-7017, 2560) (-14007, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7017, 2560) (-14007, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell007 :
    qlt (-14007, 5120) (-699, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14007, 5120) (-699, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell008 :
    qlt (-699, 256) (-13953, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-699, 256) (-13953, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell009 :
    qlt (-13953, 5120) (-6963, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13953, 5120) (-6963, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell010 :
    qlt (-6963, 2560) (-13899, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6963, 2560) (-13899, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell011 :
    qlt (-13899, 5120) (-867, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13899, 5120) (-867, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_056_cell012 :
    qlt (-867, 320) (-2769, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-867, 320) (-2769, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-3549, 1280), (-14169, 5120), (-7071, 2560), (-2823, 1024),
  (-1761, 640), (-14061, 5120), (-7017, 2560), (-14007, 5120),
  (-699, 256), (-13953, 5120), (-6963, 2560), (-13899, 5120),
  (-867, 320), (-2769, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_056_cell000.1, root088_m3_q6F_zneg_056_cell000.2, root088_m3_q6F_zneg_056_cell001.1, root088_m3_q6F_zneg_056_cell001.2, root088_m3_q6F_zneg_056_cell002.1, root088_m3_q6F_zneg_056_cell002.2, root088_m3_q6F_zneg_056_cell003.1, root088_m3_q6F_zneg_056_cell003.2, root088_m3_q6F_zneg_056_cell004.1, root088_m3_q6F_zneg_056_cell004.2, root088_m3_q6F_zneg_056_cell005.1, root088_m3_q6F_zneg_056_cell005.2, root088_m3_q6F_zneg_056_cell006.1, root088_m3_q6F_zneg_056_cell006.2, root088_m3_q6F_zneg_056_cell007.1, root088_m3_q6F_zneg_056_cell007.2, root088_m3_q6F_zneg_056_cell008.1, root088_m3_q6F_zneg_056_cell008.2, root088_m3_q6F_zneg_056_cell009.1, root088_m3_q6F_zneg_056_cell009.2, root088_m3_q6F_zneg_056_cell010.1, root088_m3_q6F_zneg_056_cell010.2, root088_m3_q6F_zneg_056_cell011.1, root088_m3_q6F_zneg_056_cell011.2, root088_m3_q6F_zneg_056_cell012.1, root088_m3_q6F_zneg_056_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R002

end
