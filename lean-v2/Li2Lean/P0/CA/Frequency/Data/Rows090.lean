/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows090.rows090_0.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows090.rows090_1.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows090.rows090_2.Assemble
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows090.rows090_3.Assemble

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem rows090_length : rows090.length = 128 := by decide +kernel

theorem rows090_valid : CellsValid rows090 := by
  unfold rows090 rows090I
  simp only [List.map_append]
  exact (cellsValid_append (cellsValid_append (cellsValid_append (shardCheck_valid rows090_0_check) (shardCheck_valid rows090_1_check)) (shardCheck_valid rows090_2_check)) (shardCheck_valid rows090_3_check))

end Li2Lean.P0.CA.Frequency.Data
end
