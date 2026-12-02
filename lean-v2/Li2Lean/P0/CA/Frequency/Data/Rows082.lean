/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows082.rows082_0.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows082.rows082_1.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows082.rows082_2.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows082.rows082_3.Assemble

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem rows082_length : rows082.length = 128 := by decide +kernel

theorem rows082_valid : CellsValid rows082 := by
  unfold rows082 rows082I
  simp only [List.map_append]
  exact (cellsValid_append (cellsValid_append (cellsValid_append (shardCheck_valid rows082_0_check) (shardCheck_valid rows082_1_check)) (shardCheck_valid rows082_2_check)) (shardCheck_valid rows082_3_check))

end Li2Lean.P0.CA.Frequency.Data
end
