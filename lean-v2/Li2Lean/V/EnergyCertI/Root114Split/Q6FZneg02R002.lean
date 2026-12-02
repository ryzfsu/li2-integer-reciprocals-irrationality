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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R002

open IK

private theorem root088_m3_q6F_zneg_014_cell000 :
    qlt (-3597, 640) (-11505, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3597, 640) (-11505, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell001 :
    qlt (-11505, 2048) (-28749, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11505, 2048) (-28749, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell002 :
    qlt (-28749, 5120) (-57471, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28749, 5120) (-57471, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell003 :
    qlt (-57471, 10240) (-14361, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57471, 10240) (-14361, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell004 :
    qlt (-14361, 2560) (-57417, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14361, 2560) (-57417, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell005 :
    qlt (-57417, 10240) (-5739, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57417, 10240) (-5739, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell006 :
    qlt (-5739, 1024) (-57363, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5739, 1024) (-57363, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell007 :
    qlt (-57363, 10240) (-7167, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57363, 10240) (-7167, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell008 :
    qlt (-7167, 1280) (-57309, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7167, 1280) (-57309, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell009 :
    qlt (-57309, 10240) (-28641, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57309, 10240) (-28641, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell010 :
    qlt (-28641, 5120) (-11451, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28641, 5120) (-11451, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell011 :
    qlt (-11451, 2048) (-14307, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11451, 2048) (-14307, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_014_cell012 :
    qlt (-14307, 2560) (-28587, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14307, 2560) (-28587, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-3597, 640), (-11505, 2048), (-28749, 5120), (-57471, 10240),
  (-14361, 2560), (-57417, 10240), (-5739, 1024), (-57363, 10240),
  (-7167, 1280), (-57309, 10240), (-28641, 5120), (-11451, 2048),
  (-14307, 2560), (-28587, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_014_cell000.1, root088_m3_q6F_zneg_014_cell000.2, root088_m3_q6F_zneg_014_cell001.1, root088_m3_q6F_zneg_014_cell001.2, root088_m3_q6F_zneg_014_cell002.1, root088_m3_q6F_zneg_014_cell002.2, root088_m3_q6F_zneg_014_cell003.1, root088_m3_q6F_zneg_014_cell003.2, root088_m3_q6F_zneg_014_cell004.1, root088_m3_q6F_zneg_014_cell004.2, root088_m3_q6F_zneg_014_cell005.1, root088_m3_q6F_zneg_014_cell005.2, root088_m3_q6F_zneg_014_cell006.1, root088_m3_q6F_zneg_014_cell006.2, root088_m3_q6F_zneg_014_cell007.1, root088_m3_q6F_zneg_014_cell007.2, root088_m3_q6F_zneg_014_cell008.1, root088_m3_q6F_zneg_014_cell008.2, root088_m3_q6F_zneg_014_cell009.1, root088_m3_q6F_zneg_014_cell009.2, root088_m3_q6F_zneg_014_cell010.1, root088_m3_q6F_zneg_014_cell010.2, root088_m3_q6F_zneg_014_cell011.1, root088_m3_q6F_zneg_014_cell011.2, root088_m3_q6F_zneg_014_cell012.1, root088_m3_q6F_zneg_014_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R002

end
