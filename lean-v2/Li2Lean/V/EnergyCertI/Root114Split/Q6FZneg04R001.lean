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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R001

open IK

private theorem root088_m3_q6F_zneg_025_cell000 :
    qlt (-25077, 5120) (-2505, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25077, 5120) (-2505, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell001 :
    qlt (-2505, 512) (-25023, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2505, 512) (-25023, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell002 :
    qlt (-25023, 5120) (-6249, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25023, 5120) (-6249, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell003 :
    qlt (-6249, 1280) (-24969, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6249, 1280) (-24969, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell004 :
    qlt (-24969, 5120) (-12471, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24969, 5120) (-12471, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell005 :
    qlt (-12471, 2560) (-4983, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12471, 2560) (-4983, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell006 :
    qlt (-4983, 1024) (-3111, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-4983, 1024) (-3111, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell007 :
    qlt (-3111, 640) (-24861, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3111, 640) (-24861, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell008 :
    qlt (-24861, 5120) (-12417, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24861, 5120) (-12417, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell009 :
    qlt (-12417, 2560) (-24807, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12417, 2560) (-24807, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell010 :
    qlt (-24807, 5120) (-1239, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24807, 5120) (-1239, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell011 :
    qlt (-1239, 256) (-24753, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1239, 256) (-24753, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_025_cell012 :
    qlt (-24753, 5120) (-12363, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-24753, 5120) (-12363, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-25077, 5120), (-2505, 512), (-25023, 5120), (-6249, 1280),
  (-24969, 5120), (-12471, 2560), (-4983, 1024), (-3111, 640),
  (-24861, 5120), (-12417, 2560), (-24807, 5120), (-1239, 256),
  (-24753, 5120), (-12363, 2560)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_025_cell000.1, root088_m3_q6F_zneg_025_cell000.2, root088_m3_q6F_zneg_025_cell001.1, root088_m3_q6F_zneg_025_cell001.2, root088_m3_q6F_zneg_025_cell002.1, root088_m3_q6F_zneg_025_cell002.2, root088_m3_q6F_zneg_025_cell003.1, root088_m3_q6F_zneg_025_cell003.2, root088_m3_q6F_zneg_025_cell004.1, root088_m3_q6F_zneg_025_cell004.2, root088_m3_q6F_zneg_025_cell005.1, root088_m3_q6F_zneg_025_cell005.2, root088_m3_q6F_zneg_025_cell006.1, root088_m3_q6F_zneg_025_cell006.2, root088_m3_q6F_zneg_025_cell007.1, root088_m3_q6F_zneg_025_cell007.2, root088_m3_q6F_zneg_025_cell008.1, root088_m3_q6F_zneg_025_cell008.2, root088_m3_q6F_zneg_025_cell009.1, root088_m3_q6F_zneg_025_cell009.2, root088_m3_q6F_zneg_025_cell010.1, root088_m3_q6F_zneg_025_cell010.2, root088_m3_q6F_zneg_025_cell011.1, root088_m3_q6F_zneg_025_cell011.2, root088_m3_q6F_zneg_025_cell012.1, root088_m3_q6F_zneg_025_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg04R001

end
