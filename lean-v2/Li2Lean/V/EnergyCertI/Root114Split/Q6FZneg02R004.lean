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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R004

open IK

private theorem root088_m3_q6F_zneg_016_cell000 :
    qlt (-7059, 1280) (-28209, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7059, 1280) (-28209, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell001 :
    qlt (-28209, 5120) (-14091, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28209, 5120) (-14091, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell002 :
    qlt (-14091, 2560) (-5631, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14091, 2560) (-5631, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell003 :
    qlt (-5631, 1024) (-879, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5631, 1024) (-879, 160)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell004 :
    qlt (-879, 160) (-28101, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-879, 160) (-28101, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell005 :
    qlt (-28101, 5120) (-14037, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28101, 5120) (-14037, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell006 :
    qlt (-14037, 2560) (-28047, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-14037, 2560) (-28047, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell007 :
    qlt (-28047, 5120) (-1401, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-28047, 5120) (-1401, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell008 :
    qlt (-1401, 256) (-27993, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1401, 256) (-27993, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell009 :
    qlt (-27993, 5120) (-13983, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27993, 5120) (-13983, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell010 :
    qlt (-13983, 2560) (-27939, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13983, 2560) (-27939, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell011 :
    qlt (-27939, 5120) (-3489, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-27939, 5120) (-3489, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_016_cell012 :
    qlt (-3489, 640) (-5577, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3489, 640) (-5577, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-7059, 1280), (-28209, 5120), (-14091, 2560), (-5631, 1024),
  (-879, 160), (-28101, 5120), (-14037, 2560), (-28047, 5120),
  (-1401, 256), (-27993, 5120), (-13983, 2560), (-27939, 5120),
  (-3489, 640), (-5577, 1024)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_016_cell000.1, root088_m3_q6F_zneg_016_cell000.2, root088_m3_q6F_zneg_016_cell001.1, root088_m3_q6F_zneg_016_cell001.2, root088_m3_q6F_zneg_016_cell002.1, root088_m3_q6F_zneg_016_cell002.2, root088_m3_q6F_zneg_016_cell003.1, root088_m3_q6F_zneg_016_cell003.2, root088_m3_q6F_zneg_016_cell004.1, root088_m3_q6F_zneg_016_cell004.2, root088_m3_q6F_zneg_016_cell005.1, root088_m3_q6F_zneg_016_cell005.2, root088_m3_q6F_zneg_016_cell006.1, root088_m3_q6F_zneg_016_cell006.2, root088_m3_q6F_zneg_016_cell007.1, root088_m3_q6F_zneg_016_cell007.2, root088_m3_q6F_zneg_016_cell008.1, root088_m3_q6F_zneg_016_cell008.2, root088_m3_q6F_zneg_016_cell009.1, root088_m3_q6F_zneg_016_cell009.2, root088_m3_q6F_zneg_016_cell010.1, root088_m3_q6F_zneg_016_cell010.2, root088_m3_q6F_zneg_016_cell011.1, root088_m3_q6F_zneg_016_cell011.2, root088_m3_q6F_zneg_016_cell012.1, root088_m3_q6F_zneg_016_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg02R004

end
