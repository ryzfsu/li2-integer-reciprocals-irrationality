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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo02R004

open IK

private theorem root088_m3_q6F_vlo_018_cell000 :
    qlt (13773, 128000) (5539, 51200) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (13773, 128000) (5539, 51200)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell001 :
    qlt (5539, 51200) (6961, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (5539, 51200) (6961, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell002 :
    qlt (6961, 64000) (27993, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (6961, 64000) (27993, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell003 :
    qlt (27993, 256000) (14071, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (27993, 256000) (14071, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell004 :
    qlt (14071, 128000) (28291, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (14071, 128000) (28291, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell005 :
    qlt (28291, 256000) (711, 6400) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (28291, 256000) (711, 6400)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell006 :
    qlt (711, 6400) (28589, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (711, 6400) (28589, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell007 :
    qlt (28589, 256000) (14369, 128000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (28589, 256000) (14369, 128000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell008 :
    qlt (14369, 128000) (28887, 256000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (14369, 128000) (28887, 256000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_vlo_018_cell009 :
    qlt (28887, 256000) (7259, 64000) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .vlo) (28887, 256000) (7259, 64000)) (kvQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .vlo) (kvQ 6) [
  (13773, 128000), (5539, 51200), (6961, 64000), (27993, 256000),
  (14071, 128000), (28291, 256000), (711, 6400), (28589, 256000),
  (14369, 128000), (28887, 256000), (7259, 64000)] = true := by
  simp only [cellsOK, root088_m3_q6F_vlo_018_cell000.1, root088_m3_q6F_vlo_018_cell000.2, root088_m3_q6F_vlo_018_cell001.1, root088_m3_q6F_vlo_018_cell001.2, root088_m3_q6F_vlo_018_cell002.1, root088_m3_q6F_vlo_018_cell002.2, root088_m3_q6F_vlo_018_cell003.1, root088_m3_q6F_vlo_018_cell003.2, root088_m3_q6F_vlo_018_cell004.1, root088_m3_q6F_vlo_018_cell004.2, root088_m3_q6F_vlo_018_cell005.1, root088_m3_q6F_vlo_018_cell005.2, root088_m3_q6F_vlo_018_cell006.1, root088_m3_q6F_vlo_018_cell006.2, root088_m3_q6F_vlo_018_cell007.1, root088_m3_q6F_vlo_018_cell007.2, root088_m3_q6F_vlo_018_cell008.1, root088_m3_q6F_vlo_018_cell008.2, root088_m3_q6F_vlo_018_cell009.1, root088_m3_q6F_vlo_018_cell009.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FVlo02R004

end
