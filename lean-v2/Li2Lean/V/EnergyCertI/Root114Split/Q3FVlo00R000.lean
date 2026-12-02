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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R000

open IK

private theorem root088_m3_q3F_vlo_000_cell000 :
    qlt (1, 250) (81, 12800) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1, 250) (81, 12800)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell001 :
    qlt (81, 12800) (959, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (81, 12800) (959, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell002 :
    qlt (959, 128000) (277, 32000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (959, 128000) (277, 32000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell003 :
    qlt (277, 32000) (473, 51200) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (277, 32000) (473, 51200)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell004 :
    qlt (473, 51200) (1257, 128000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (473, 51200) (1257, 128000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell005 :
    qlt (1257, 128000) (2663, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (1257, 128000) (2663, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell006 :
    qlt (2663, 256000) (703, 64000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2663, 256000) (703, 64000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell007 :
    qlt (703, 64000) (2961, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (703, 64000) (2961, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell008 :
    qlt (2961, 256000) (311, 25600) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (2961, 256000) (311, 25600)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q3F_vlo_000_cell009 :
    qlt (311, 25600) (3259, 256000) = true ∧ hiLt ((fieldUB q3D 3 vLogRF .vlo) (311, 25600) (3259, 256000)) (kvQ 3) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q3D 3 vLogRF .vlo) (kvQ 3) [
  (1, 250), (81, 12800), (959, 128000), (277, 32000),
  (473, 51200), (1257, 128000), (2663, 256000), (703, 64000),
  (2961, 256000), (311, 25600), (3259, 256000)] = true := by
  simp only [cellsOK, root088_m3_q3F_vlo_000_cell000.1, root088_m3_q3F_vlo_000_cell000.2, root088_m3_q3F_vlo_000_cell001.1, root088_m3_q3F_vlo_000_cell001.2, root088_m3_q3F_vlo_000_cell002.1, root088_m3_q3F_vlo_000_cell002.2, root088_m3_q3F_vlo_000_cell003.1, root088_m3_q3F_vlo_000_cell003.2, root088_m3_q3F_vlo_000_cell004.1, root088_m3_q3F_vlo_000_cell004.2, root088_m3_q3F_vlo_000_cell005.1, root088_m3_q3F_vlo_000_cell005.2, root088_m3_q3F_vlo_000_cell006.1, root088_m3_q3F_vlo_000_cell006.2, root088_m3_q3F_vlo_000_cell007.1, root088_m3_q3F_vlo_000_cell007.2, root088_m3_q3F_vlo_000_cell008.1, root088_m3_q3F_vlo_000_cell008.2, root088_m3_q3F_vlo_000_cell009.1, root088_m3_q3F_vlo_000_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q3FVlo00R000

end
