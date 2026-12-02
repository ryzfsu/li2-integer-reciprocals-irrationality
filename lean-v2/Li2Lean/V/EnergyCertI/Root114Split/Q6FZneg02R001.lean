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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R001

open IK

private theorem root088_m3_q6F_zneg_013_cell000 :
    qlt (-57903, 10240) (-14469, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57903, 10240) (-14469, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell001 :
    qlt (-14469, 2560) (-57849, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14469, 2560) (-57849, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell002 :
    qlt (-57849, 10240) (-28911, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57849, 10240) (-28911, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell003 :
    qlt (-28911, 5120) (-11559, 2048) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28911, 5120) (-11559, 2048)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell004 :
    qlt (-11559, 2048) (-7221, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-11559, 2048) (-7221, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell005 :
    qlt (-7221, 1280) (-57741, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7221, 1280) (-57741, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell006 :
    qlt (-57741, 10240) (-28857, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57741, 10240) (-28857, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell007 :
    qlt (-28857, 5120) (-57687, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28857, 5120) (-57687, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell008 :
    qlt (-57687, 10240) (-2883, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57687, 10240) (-2883, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell009 :
    qlt (-2883, 512) (-57633, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2883, 512) (-57633, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell010 :
    qlt (-57633, 10240) (-28803, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57633, 10240) (-28803, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell011 :
    qlt (-28803, 5120) (-57579, 10240) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28803, 5120) (-57579, 10240)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_013_cell012 :
    qlt (-57579, 10240) (-3597, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-57579, 10240) (-3597, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-57903, 10240), (-14469, 2560), (-57849, 10240), (-28911, 5120),
  (-11559, 2048), (-7221, 1280), (-57741, 10240), (-28857, 5120),
  (-57687, 10240), (-2883, 512), (-57633, 10240), (-28803, 5120),
  (-57579, 10240), (-3597, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_013_cell000.1, root088_m3_q6F_zneg_013_cell000.2, root088_m3_q6F_zneg_013_cell001.1, root088_m3_q6F_zneg_013_cell001.2, root088_m3_q6F_zneg_013_cell002.1, root088_m3_q6F_zneg_013_cell002.2, root088_m3_q6F_zneg_013_cell003.1, root088_m3_q6F_zneg_013_cell003.2, root088_m3_q6F_zneg_013_cell004.1, root088_m3_q6F_zneg_013_cell004.2, root088_m3_q6F_zneg_013_cell005.1, root088_m3_q6F_zneg_013_cell005.2, root088_m3_q6F_zneg_013_cell006.1, root088_m3_q6F_zneg_013_cell006.2, root088_m3_q6F_zneg_013_cell007.1, root088_m3_q6F_zneg_013_cell007.2, root088_m3_q6F_zneg_013_cell008.1, root088_m3_q6F_zneg_013_cell008.2, root088_m3_q6F_zneg_013_cell009.1, root088_m3_q6F_zneg_013_cell009.2, root088_m3_q6F_zneg_013_cell010.1, root088_m3_q6F_zneg_013_cell010.2, root088_m3_q6F_zneg_013_cell011.1, root088_m3_q6F_zneg_013_cell011.2, root088_m3_q6F_zneg_013_cell012.1, root088_m3_q6F_zneg_013_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R001

end
