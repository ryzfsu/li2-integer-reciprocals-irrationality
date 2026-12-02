/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyPenaltyActual093.Kit

@[expose] public section
namespace Li2Lean.P0.Q11Data.TailSplit093
open Li2Lean.F_L8 Li2Lean.P0.CA.Receipt

theorem g040 :
    ((q11FrequencyTailCells.drop 40).take 4).all q11CellCheckZ = true := by
  decide +kernel

end Li2Lean.P0.Q11Data.TailSplit093
end
