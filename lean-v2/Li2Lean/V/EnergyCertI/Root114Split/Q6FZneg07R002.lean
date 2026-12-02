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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R002

open IK

private theorem root088_m3_q6F_zneg_044_cell000 :
    qlt (-2301, 640) (-18381, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2301, 640) (-18381, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell001 :
    qlt (-18381, 5120) (-9177, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18381, 5120) (-9177, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell002 :
    qlt (-9177, 2560) (-18327, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9177, 2560) (-18327, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell003 :
    qlt (-18327, 5120) (-915, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18327, 5120) (-915, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell004 :
    qlt (-915, 256) (-18273, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-915, 256) (-18273, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell005 :
    qlt (-18273, 5120) (-9123, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18273, 5120) (-9123, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell006 :
    qlt (-9123, 2560) (-18219, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9123, 2560) (-18219, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell007 :
    qlt (-18219, 5120) (-1137, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18219, 5120) (-1137, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell008 :
    qlt (-1137, 320) (-3633, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1137, 320) (-3633, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell009 :
    qlt (-3633, 1024) (-9069, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3633, 1024) (-9069, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell010 :
    qlt (-9069, 2560) (-18111, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-9069, 2560) (-18111, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell011 :
    qlt (-18111, 5120) (-4521, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-18111, 5120) (-4521, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_044_cell012 :
    qlt (-4521, 1280) (-18057, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4521, 1280) (-18057, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-2301, 640), (-18381, 5120), (-9177, 2560), (-18327, 5120),
  (-915, 256), (-18273, 5120), (-9123, 2560), (-18219, 5120),
  (-1137, 320), (-3633, 1024), (-9069, 2560), (-18111, 5120),
  (-4521, 1280), (-18057, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_044_cell000.1, root088_m3_q6F_zneg_044_cell000.2, root088_m3_q6F_zneg_044_cell001.1, root088_m3_q6F_zneg_044_cell001.2, root088_m3_q6F_zneg_044_cell002.1, root088_m3_q6F_zneg_044_cell002.2, root088_m3_q6F_zneg_044_cell003.1, root088_m3_q6F_zneg_044_cell003.2, root088_m3_q6F_zneg_044_cell004.1, root088_m3_q6F_zneg_044_cell004.2, root088_m3_q6F_zneg_044_cell005.1, root088_m3_q6F_zneg_044_cell005.2, root088_m3_q6F_zneg_044_cell006.1, root088_m3_q6F_zneg_044_cell006.2, root088_m3_q6F_zneg_044_cell007.1, root088_m3_q6F_zneg_044_cell007.2, root088_m3_q6F_zneg_044_cell008.1, root088_m3_q6F_zneg_044_cell008.2, root088_m3_q6F_zneg_044_cell009.1, root088_m3_q6F_zneg_044_cell009.2, root088_m3_q6F_zneg_044_cell010.1, root088_m3_q6F_zneg_044_cell010.2, root088_m3_q6F_zneg_044_cell011.1, root088_m3_q6F_zneg_044_cell011.2, root088_m3_q6F_zneg_044_cell012.1, root088_m3_q6F_zneg_044_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg07R002

end
