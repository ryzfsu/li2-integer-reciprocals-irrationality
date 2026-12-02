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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg03R004

open IK

private theorem root088_m3_q6F_zneg_022_cell000 :
    qlt (-2613, 512) (-26103, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-2613, 512) (-26103, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell001 :
    qlt (-26103, 5120) (-6519, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26103, 5120) (-6519, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell002 :
    qlt (-6519, 1280) (-26049, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-6519, 1280) (-26049, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell003 :
    qlt (-26049, 5120) (-13011, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-26049, 5120) (-13011, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell004 :
    qlt (-13011, 2560) (-5199, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-13011, 2560) (-5199, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell005 :
    qlt (-5199, 1024) (-1623, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-5199, 1024) (-1623, 320)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell006 :
    qlt (-1623, 320) (-25941, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1623, 320) (-25941, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell007 :
    qlt (-25941, 5120) (-12957, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25941, 5120) (-12957, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell008 :
    qlt (-12957, 2560) (-25887, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12957, 2560) (-25887, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell009 :
    qlt (-25887, 5120) (-1293, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25887, 5120) (-1293, 256)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell010 :
    qlt (-1293, 256) (-25833, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1293, 256) (-25833, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell011 :
    qlt (-25833, 5120) (-12903, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-25833, 5120) (-12903, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_022_cell012 :
    qlt (-12903, 2560) (-25779, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-12903, 2560) (-25779, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-2613, 512), (-26103, 5120), (-6519, 1280), (-26049, 5120),
  (-13011, 2560), (-5199, 1024), (-1623, 320), (-25941, 5120),
  (-12957, 2560), (-25887, 5120), (-1293, 256), (-25833, 5120),
  (-12903, 2560), (-25779, 5120)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_022_cell000.1, root088_m3_q6F_zneg_022_cell000.2, root088_m3_q6F_zneg_022_cell001.1, root088_m3_q6F_zneg_022_cell001.2, root088_m3_q6F_zneg_022_cell002.1, root088_m3_q6F_zneg_022_cell002.2, root088_m3_q6F_zneg_022_cell003.1, root088_m3_q6F_zneg_022_cell003.2, root088_m3_q6F_zneg_022_cell004.1, root088_m3_q6F_zneg_022_cell004.2, root088_m3_q6F_zneg_022_cell005.1, root088_m3_q6F_zneg_022_cell005.2, root088_m3_q6F_zneg_022_cell006.1, root088_m3_q6F_zneg_022_cell006.2, root088_m3_q6F_zneg_022_cell007.1, root088_m3_q6F_zneg_022_cell007.2, root088_m3_q6F_zneg_022_cell008.1, root088_m3_q6F_zneg_022_cell008.2, root088_m3_q6F_zneg_022_cell009.1, root088_m3_q6F_zneg_022_cell009.2, root088_m3_q6F_zneg_022_cell010.1, root088_m3_q6F_zneg_022_cell010.2, root088_m3_q6F_zneg_022_cell011.1, root088_m3_q6F_zneg_022_cell011.2, root088_m3_q6F_zneg_022_cell012.1, root088_m3_q6F_zneg_022_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg03R004

end
