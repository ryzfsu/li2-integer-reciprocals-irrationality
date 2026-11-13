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

public import Li2Lean.V.EnergyCertI.Q5Rows
public import Li2Lean.V.EnergyCertI.Consts

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 1404 transcendental evaluations (energy mode). -/
theorem q5E_pp_23_36 :
    energyShardOK q5D 5 vLogRE .pp 23 36 (-320480497861865201) = true := by
  decide +kernel

/-- 1496 transcendental evaluations (energy mode). -/
theorem q5E_pp_36_52 :
    energyShardOK q5D 5 vLogRE .pp 36 52 (-337803968144204141) = true := by
  decide +kernel

/-- 1444 transcendental evaluations (energy mode). -/
theorem q5E_pp_52_71 :
    energyShardOK q5D 5 vLogRE .pp 52 71 (-302285962648152416) = true := by
  decide +kernel

/-- 1470 transcendental evaluations (energy mode). -/
theorem q5E_pp_71_99 :
    energyShardOK q5D 5 vLogRE .pp 71 99 (-631723806881494613) = true := by
  decide +kernel

/-- 741 transcendental evaluations (energy mode). -/
theorem q5E_pp_99_137 :
    energyShardOK q5D 5 vLogRE .pp 99 137 (-595815225094322797) = true := by
  decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q5E_dq_0_1 :
    energyShardOK q5D 5 vLogRE .dq 0 1 (-38663558699897852709) = true := by
  decide +kernel

end Li2Lean.V.EnergyCertI

end
