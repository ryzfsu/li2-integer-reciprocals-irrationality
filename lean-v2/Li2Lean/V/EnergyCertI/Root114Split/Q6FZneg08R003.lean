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


namespace Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R003

open IK

private theorem root088_m3_q6F_zneg_051_cell000 :
    qlt (-15951, 5120) (-3981, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15951, 5120) (-3981, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell001 :
    qlt (-3981, 1280) (-15897, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3981, 1280) (-15897, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell002 :
    qlt (-15897, 5120) (-1587, 512) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15897, 5120) (-1587, 512)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell003 :
    qlt (-1587, 512) (-15843, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1587, 512) (-15843, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell004 :
    qlt (-15843, 5120) (-1977, 640) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15843, 5120) (-1977, 640)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell005 :
    qlt (-1977, 640) (-15789, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-1977, 640) (-15789, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell006 :
    qlt (-15789, 5120) (-7881, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15789, 5120) (-7881, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell007 :
    qlt (-7881, 2560) (-3147, 1024) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7881, 2560) (-3147, 1024)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell008 :
    qlt (-3147, 1024) (-3927, 1280) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3147, 1024) (-3927, 1280)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell009 :
    qlt (-3927, 1280) (-15681, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-3927, 1280) (-15681, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell010 :
    qlt (-15681, 5120) (-7827, 2560) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15681, 5120) (-7827, 2560)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell011 :
    qlt (-7827, 2560) (-15627, 5120) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-7827, 2560) (-15627, 5120)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

private theorem root088_m3_q6F_zneg_051_cell012 :
    qlt (-15627, 5120) (-195, 64) = true ∧ hiLt ((fieldUB q6D 6 vLogRF .zneg) (-15627, 5120) (-195, 64)) (kzQ 6) = true :=
  cell_of_fast (by decide +kernel)

theorem receipt :
    cellsOK (fieldUB q6D 6 vLogRF .zneg) (kzQ 6) [
  (-15951, 5120), (-3981, 1280), (-15897, 5120), (-1587, 512),
  (-15843, 5120), (-1977, 640), (-15789, 5120), (-7881, 2560),
  (-3147, 1024), (-3927, 1280), (-15681, 5120), (-7827, 2560),
  (-15627, 5120), (-195, 64)] = true := by
  simp only [cellsOK, root088_m3_q6F_zneg_051_cell000.1, root088_m3_q6F_zneg_051_cell000.2, root088_m3_q6F_zneg_051_cell001.1, root088_m3_q6F_zneg_051_cell001.2, root088_m3_q6F_zneg_051_cell002.1, root088_m3_q6F_zneg_051_cell002.2, root088_m3_q6F_zneg_051_cell003.1, root088_m3_q6F_zneg_051_cell003.2, root088_m3_q6F_zneg_051_cell004.1, root088_m3_q6F_zneg_051_cell004.2, root088_m3_q6F_zneg_051_cell005.1, root088_m3_q6F_zneg_051_cell005.2, root088_m3_q6F_zneg_051_cell006.1, root088_m3_q6F_zneg_051_cell006.2, root088_m3_q6F_zneg_051_cell007.1, root088_m3_q6F_zneg_051_cell007.2, root088_m3_q6F_zneg_051_cell008.1, root088_m3_q6F_zneg_051_cell008.2, root088_m3_q6F_zneg_051_cell009.1, root088_m3_q6F_zneg_051_cell009.2, root088_m3_q6F_zneg_051_cell010.1, root088_m3_q6F_zneg_051_cell010.2, root088_m3_q6F_zneg_051_cell011.1, root088_m3_q6F_zneg_051_cell011.2, root088_m3_q6F_zneg_051_cell012.1, root088_m3_q6F_zneg_051_cell012.2, Bool.true_and]

end Li2Lean.V.EnergyCertI.Root114Split.Q6FZneg08R003

end
