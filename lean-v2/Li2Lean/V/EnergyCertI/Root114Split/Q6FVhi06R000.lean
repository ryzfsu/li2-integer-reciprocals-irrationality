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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi06R000

open IK

private theorem root088_m3_q6F_vhi_042_cell000 :
    qlt (1177, 1280) (589, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1177, 1280) (589, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell001 :
    qlt (589, 640) (2357, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (589, 640) (2357, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell002 :
    qlt (2357, 2560) (1179, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2357, 2560) (1179, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell003 :
    qlt (1179, 1280) (2359, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1179, 1280) (2359, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell004 :
    qlt (2359, 2560) (59, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2359, 2560) (59, 64)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell005 :
    qlt (59, 64) (2361, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (59, 64) (2361, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell006 :
    qlt (2361, 2560) (1181, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2361, 2560) (1181, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell007 :
    qlt (1181, 1280) (2363, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (1181, 1280) (2363, 2560)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell008 :
    qlt (2363, 2560) (591, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (2363, 2560) (591, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_042_cell009 :
    qlt (591, 640) (473, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (591, 640) (473, 512)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (1177, 1280), (589, 640), (2357, 2560), (1179, 1280),
  (2359, 2560), (59, 64), (2361, 2560), (1181, 1280),
  (2363, 2560), (591, 640), (473, 512)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_042_cell000.1, root088_m3_q6F_vhi_042_cell000.2, root088_m3_q6F_vhi_042_cell001.1, root088_m3_q6F_vhi_042_cell001.2, root088_m3_q6F_vhi_042_cell002.1, root088_m3_q6F_vhi_042_cell002.2, root088_m3_q6F_vhi_042_cell003.1, root088_m3_q6F_vhi_042_cell003.2, root088_m3_q6F_vhi_042_cell004.1, root088_m3_q6F_vhi_042_cell004.2, root088_m3_q6F_vhi_042_cell005.1, root088_m3_q6F_vhi_042_cell005.2, root088_m3_q6F_vhi_042_cell006.1, root088_m3_q6F_vhi_042_cell006.2, root088_m3_q6F_vhi_042_cell007.1, root088_m3_q6F_vhi_042_cell007.2, root088_m3_q6F_vhi_042_cell008.1, root088_m3_q6F_vhi_042_cell008.2, root088_m3_q6F_vhi_042_cell009.1, root088_m3_q6F_vhi_042_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi06R000

end
