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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi00R000

open IK

private theorem root088_m3_q6F_vhi_000_cell000 :
    qlt (3, 5) (769, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (3, 5) (769, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell001 :
    qlt (769, 1280) (77, 128) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (769, 1280) (77, 128)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell002 :
    qlt (77, 128) (771, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (77, 128) (771, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell003 :
    qlt (771, 1280) (193, 320) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (771, 1280) (193, 320)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell004 :
    qlt (193, 320) (773, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (193, 320) (773, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell005 :
    qlt (773, 1280) (387, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (773, 1280) (387, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell006 :
    qlt (387, 640) (155, 256) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (387, 640) (155, 256)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell007 :
    qlt (155, 256) (97, 160) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (155, 256) (97, 160)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell008 :
    qlt (97, 160) (777, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (97, 160) (777, 1280)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vhi_000_cell009 :
    qlt (777, 1280) (389, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vhi) (777, 1280) (389, 640)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vhi) (kvQ 6) [
  (3, 5), (769, 1280), (77, 128), (771, 1280),
  (193, 320), (773, 1280), (387, 640), (155, 256),
  (97, 160), (777, 1280), (389, 640)] = true := by
  simp only [cellsOK, root088_m3_q6F_vhi_000_cell000.1, root088_m3_q6F_vhi_000_cell000.2, root088_m3_q6F_vhi_000_cell001.1, root088_m3_q6F_vhi_000_cell001.2, root088_m3_q6F_vhi_000_cell002.1, root088_m3_q6F_vhi_000_cell002.2, root088_m3_q6F_vhi_000_cell003.1, root088_m3_q6F_vhi_000_cell003.2, root088_m3_q6F_vhi_000_cell004.1, root088_m3_q6F_vhi_000_cell004.2, root088_m3_q6F_vhi_000_cell005.1, root088_m3_q6F_vhi_000_cell005.2, root088_m3_q6F_vhi_000_cell006.1, root088_m3_q6F_vhi_000_cell006.2, root088_m3_q6F_vhi_000_cell007.1, root088_m3_q6F_vhi_000_cell007.2, root088_m3_q6F_vhi_000_cell008.1, root088_m3_q6F_vhi_000_cell008.2, root088_m3_q6F_vhi_000_cell009.1, root088_m3_q6F_vhi_000_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVhi00R000

end
