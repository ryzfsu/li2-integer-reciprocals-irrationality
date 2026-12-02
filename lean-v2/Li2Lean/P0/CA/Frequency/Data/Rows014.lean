/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows014.rows014_0.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows014.rows014_1.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows014.rows014_2.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows014.rows014_3.Assemble

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem rows014_length : rows014.length = 128 := by decide +kernel

theorem rows014_valid : CellsValid rows014 := by
  unfold rows014 rows014I
  simp only [List.map_append]
  exact (cellsValid_append (cellsValid_append (cellsValid_append (shardCheck_valid rows014_0_check) (shardCheck_valid rows014_1_check)) (shardCheck_valid rows014_2_check)) (shardCheck_valid rows014_3_check))

end Li2Lean.P0.CA.Frequency.Data
end
