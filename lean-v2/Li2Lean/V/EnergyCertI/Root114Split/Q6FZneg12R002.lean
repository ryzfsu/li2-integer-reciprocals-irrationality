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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R002

open IK

private theorem root088_m3_q6F_zneg_074_cell000 :
    qlt (-3939, 2560) (-7851, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3939, 2560) (-7851, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell001 :
    qlt (-7851, 5120) (-489, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7851, 5120) (-489, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell002 :
    qlt (-489, 320) (-7797, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-489, 320) (-7797, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell003 :
    qlt (-7797, 5120) (-777, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7797, 5120) (-777, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell004 :
    qlt (-777, 512) (-7743, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-777, 512) (-7743, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell005 :
    qlt (-7743, 5120) (-1929, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7743, 5120) (-1929, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell006 :
    qlt (-1929, 1280) (-7689, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1929, 1280) (-7689, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell007 :
    qlt (-7689, 5120) (-3831, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7689, 5120) (-3831, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell008 :
    qlt (-3831, 2560) (-1527, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3831, 2560) (-1527, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell009 :
    qlt (-1527, 1024) (-951, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1527, 1024) (-951, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell010 :
    qlt (-951, 640) (-7581, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-951, 640) (-7581, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell011 :
    qlt (-7581, 5120) (-3777, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7581, 5120) (-3777, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_074_cell012 :
    qlt (-3777, 2560) (-7527, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3777, 2560) (-7527, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-3939, 2560), (-7851, 5120), (-489, 320), (-7797, 5120),
  (-777, 512), (-7743, 5120), (-1929, 1280), (-7689, 5120),
  (-3831, 2560), (-1527, 1024), (-951, 640), (-7581, 5120),
  (-3777, 2560), (-7527, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_074_cell000.1, root088_m3_q6F_zneg_074_cell000.2, root088_m3_q6F_zneg_074_cell001.1, root088_m3_q6F_zneg_074_cell001.2, root088_m3_q6F_zneg_074_cell002.1, root088_m3_q6F_zneg_074_cell002.2, root088_m3_q6F_zneg_074_cell003.1, root088_m3_q6F_zneg_074_cell003.2, root088_m3_q6F_zneg_074_cell004.1, root088_m3_q6F_zneg_074_cell004.2, root088_m3_q6F_zneg_074_cell005.1, root088_m3_q6F_zneg_074_cell005.2, root088_m3_q6F_zneg_074_cell006.1, root088_m3_q6F_zneg_074_cell006.2, root088_m3_q6F_zneg_074_cell007.1, root088_m3_q6F_zneg_074_cell007.2, root088_m3_q6F_zneg_074_cell008.1, root088_m3_q6F_zneg_074_cell008.2, root088_m3_q6F_zneg_074_cell009.1, root088_m3_q6F_zneg_074_cell009.2, root088_m3_q6F_zneg_074_cell010.1, root088_m3_q6F_zneg_074_cell010.2, root088_m3_q6F_zneg_074_cell011.1, root088_m3_q6F_zneg_074_cell011.2, root088_m3_q6F_zneg_074_cell012.1, root088_m3_q6F_zneg_074_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg12R002

end
