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

public import Li2Lean.V.EnergyCertI.Q7Rows
public import Li2Lean.V.EnergyCertI.Consts

@[expose] public section


namespace Li2Lean.V.EnergyCertI

open IK

/-- 1428 transcendental evaluations (energy mode). -/
theorem q7E_pp_39_56 :
    energyShardOK q7D 7 vLogRE .pp 39 56 (-289124629846960900) = true := by
  decide +kernel

/-- 1472 transcendental evaluations (energy mode). -/
theorem q7E_pp_56_79 :
    energyShardOK q7D 7 vLogRE .pp 56 79 (-351471461357053725) = true := by
  decide +kernel

/-- 1378 transcendental evaluations (energy mode). -/
theorem q7E_pp_79_131 :
    energyShardOK q7D 7 vLogRE .pp 79 131 (-773854327265080624) = true := by
  decide +kernel

/-- 1 transcendental evaluations (energy mode). -/
theorem q7E_dq_0_1 :
    energyShardOK q7D 7 vLogRE .dq 0 1 (-45996578302510234394) = true := by
  decide +kernel

end Li2Lean.V.EnergyCertI

end
