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

public import Li2Lean.V.EnergyCertI.Q3Rows
public import Li2Lean.V.EnergyCertI.Consts
public import Li2Lean.V.EnergyCertI.NKitEq

@[expose] public section


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo02R001

open IK

private theorem root088_m3_q3F_vlo_015_cell000 :
    qlt (929, 10240) (11687, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (929, 10240) (11687, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell001 :
    qlt (11687, 128000) (23523, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (11687, 128000) (23523, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell002 :
    qlt (23523, 256000) (2959, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (23523, 256000) (2959, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell003 :
    qlt (2959, 32000) (23821, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2959, 32000) (23821, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell004 :
    qlt (23821, 256000) (2397, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (23821, 256000) (2397, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell005 :
    qlt (2397, 25600) (24119, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2397, 25600) (24119, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell006 :
    qlt (24119, 256000) (6067, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (24119, 256000) (6067, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell007 :
    qlt (6067, 64000) (24417, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (6067, 64000) (24417, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell008 :
    qlt (24417, 256000) (12283, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (24417, 256000) (12283, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_015_cell009 :
    qlt (12283, 128000) (4943, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (12283, 128000) (4943, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (929, 10240), (11687, 128000), (23523, 256000), (2959, 32000),
  (23821, 256000), (2397, 25600), (24119, 256000), (6067, 64000),
  (24417, 256000), (12283, 128000), (4943, 51200)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_015_cell000.1, root088_m3_q3F_vlo_015_cell000.2, root088_m3_q3F_vlo_015_cell001.1, root088_m3_q3F_vlo_015_cell001.2, root088_m3_q3F_vlo_015_cell002.1, root088_m3_q3F_vlo_015_cell002.2, root088_m3_q3F_vlo_015_cell003.1, root088_m3_q3F_vlo_015_cell003.2, root088_m3_q3F_vlo_015_cell004.1, root088_m3_q3F_vlo_015_cell004.2, root088_m3_q3F_vlo_015_cell005.1, root088_m3_q3F_vlo_015_cell005.2, root088_m3_q3F_vlo_015_cell006.1, root088_m3_q3F_vlo_015_cell006.2, root088_m3_q3F_vlo_015_cell007.1, root088_m3_q3F_vlo_015_cell007.2, root088_m3_q3F_vlo_015_cell008.1, root088_m3_q3F_vlo_015_cell008.2, root088_m3_q3F_vlo_015_cell009.1, root088_m3_q3F_vlo_015_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo02R001

end
