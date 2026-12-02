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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R003

open IK

private theorem root088_m3_q6F_zneg_057_cell000 :
    qlt (-2769, 1024) (-6909, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2769, 1024) (-6909, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell001 :
    qlt (-6909, 2560) (-13791, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6909, 2560) (-13791, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell002 :
    qlt (-13791, 5120) (-3441, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13791, 5120) (-3441, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell003 :
    qlt (-3441, 1280) (-13737, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3441, 1280) (-13737, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell004 :
    qlt (-13737, 5120) (-1371, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13737, 5120) (-1371, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell005 :
    qlt (-1371, 512) (-13683, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1371, 512) (-13683, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell006 :
    qlt (-13683, 5120) (-1707, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13683, 5120) (-1707, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell007 :
    qlt (-1707, 640) (-13629, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1707, 640) (-13629, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell008 :
    qlt (-13629, 5120) (-6801, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13629, 5120) (-6801, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell009 :
    qlt (-6801, 2560) (-2715, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6801, 2560) (-2715, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell010 :
    qlt (-2715, 1024) (-3387, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2715, 1024) (-3387, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell011 :
    qlt (-3387, 1280) (-13521, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3387, 1280) (-13521, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_057_cell012 :
    qlt (-13521, 5120) (-6747, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13521, 5120) (-6747, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-2769, 1024), (-6909, 2560), (-13791, 5120), (-3441, 1280),
  (-13737, 5120), (-1371, 512), (-13683, 5120), (-1707, 640),
  (-13629, 5120), (-6801, 2560), (-2715, 1024), (-3387, 1280),
  (-13521, 5120), (-6747, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_057_cell000.1, root088_m3_q6F_zneg_057_cell000.2, root088_m3_q6F_zneg_057_cell001.1, root088_m3_q6F_zneg_057_cell001.2, root088_m3_q6F_zneg_057_cell002.1, root088_m3_q6F_zneg_057_cell002.2, root088_m3_q6F_zneg_057_cell003.1, root088_m3_q6F_zneg_057_cell003.2, root088_m3_q6F_zneg_057_cell004.1, root088_m3_q6F_zneg_057_cell004.2, root088_m3_q6F_zneg_057_cell005.1, root088_m3_q6F_zneg_057_cell005.2, root088_m3_q6F_zneg_057_cell006.1, root088_m3_q6F_zneg_057_cell006.2, root088_m3_q6F_zneg_057_cell007.1, root088_m3_q6F_zneg_057_cell007.2, root088_m3_q6F_zneg_057_cell008.1, root088_m3_q6F_zneg_057_cell008.2, root088_m3_q6F_zneg_057_cell009.1, root088_m3_q6F_zneg_057_cell009.2, root088_m3_q6F_zneg_057_cell010.1, root088_m3_q6F_zneg_057_cell010.2, root088_m3_q6F_zneg_057_cell011.1, root088_m3_q6F_zneg_057_cell011.2, root088_m3_q6F_zneg_057_cell012.1, root088_m3_q6F_zneg_057_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg09R003

end
