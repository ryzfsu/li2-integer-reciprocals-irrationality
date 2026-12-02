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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg03R001

open IK

private theorem root088_m3_q6F_zneg_019_cell000 :
    qlt (-27183, 5120) (-6789, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27183, 5120) (-6789, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell001 :
    qlt (-6789, 1280) (-27129, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6789, 1280) (-27129, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell002 :
    qlt (-27129, 5120) (-13551, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27129, 5120) (-13551, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell003 :
    qlt (-13551, 2560) (-5415, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13551, 2560) (-5415, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell004 :
    qlt (-5415, 1024) (-3381, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5415, 1024) (-3381, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell005 :
    qlt (-3381, 640) (-27021, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3381, 640) (-27021, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell006 :
    qlt (-27021, 5120) (-13497, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27021, 5120) (-13497, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell007 :
    qlt (-13497, 2560) (-26967, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13497, 2560) (-26967, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell008 :
    qlt (-26967, 5120) (-1347, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26967, 5120) (-1347, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell009 :
    qlt (-1347, 256) (-26913, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1347, 256) (-26913, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell010 :
    qlt (-26913, 5120) (-13443, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26913, 5120) (-13443, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell011 :
    qlt (-13443, 2560) (-26859, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13443, 2560) (-26859, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_019_cell012 :
    qlt (-26859, 5120) (-1677, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26859, 5120) (-1677, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-27183, 5120), (-6789, 1280), (-27129, 5120), (-13551, 2560),
  (-5415, 1024), (-3381, 640), (-27021, 5120), (-13497, 2560),
  (-26967, 5120), (-1347, 256), (-26913, 5120), (-13443, 2560),
  (-26859, 5120), (-1677, 320)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_019_cell000.1, root088_m3_q6F_zneg_019_cell000.2, root088_m3_q6F_zneg_019_cell001.1, root088_m3_q6F_zneg_019_cell001.2, root088_m3_q6F_zneg_019_cell002.1, root088_m3_q6F_zneg_019_cell002.2, root088_m3_q6F_zneg_019_cell003.1, root088_m3_q6F_zneg_019_cell003.2, root088_m3_q6F_zneg_019_cell004.1, root088_m3_q6F_zneg_019_cell004.2, root088_m3_q6F_zneg_019_cell005.1, root088_m3_q6F_zneg_019_cell005.2, root088_m3_q6F_zneg_019_cell006.1, root088_m3_q6F_zneg_019_cell006.2, root088_m3_q6F_zneg_019_cell007.1, root088_m3_q6F_zneg_019_cell007.2, root088_m3_q6F_zneg_019_cell008.1, root088_m3_q6F_zneg_019_cell008.2, root088_m3_q6F_zneg_019_cell009.1, root088_m3_q6F_zneg_019_cell009.2, root088_m3_q6F_zneg_019_cell010.1, root088_m3_q6F_zneg_019_cell010.2, root088_m3_q6F_zneg_019_cell011.1, root088_m3_q6F_zneg_019_cell011.2, root088_m3_q6F_zneg_019_cell012.1, root088_m3_q6F_zneg_019_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg03R001

end
