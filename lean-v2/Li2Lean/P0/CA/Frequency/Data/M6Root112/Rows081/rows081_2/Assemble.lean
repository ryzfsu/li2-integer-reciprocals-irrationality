/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_2.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_2.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_2.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_2.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows081_2_layout : (m6_rows081_2_00 ++ (m6_rows081_2_08 ++ (m6_rows081_2_16 ++ (m6_rows081_2_24)))) = rows081_2 := rfl

theorem rows081_2_check : shardCheck rows081_2 = true := by
  change chainCheck rows081_2 (3417 : ℤ) (640 : ℕ) (endVals (3417 : ℤ) (640 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (3417 : ℤ) (640 : ℕ) (endVals (3417 : ℤ) (640 : ℕ)) = true) m6_rows081_2_layout) (M6Rows081.chainCheck_append m6_rows081_2_00 (m6_rows081_2_08 ++ (m6_rows081_2_16 ++ (m6_rows081_2_24))) (3417 : ℤ) (640 : ℕ) (endVals (3417 : ℤ) (640 : ℕ)) m6_rows081_2_00_check (M6Rows081.chainCheck_append m6_rows081_2_08 (m6_rows081_2_16 ++ (m6_rows081_2_24)) (5471 : ℤ) (1024 : ℕ) (endVals (5471 : ℤ) (1024 : ℕ)) m6_rows081_2_08_check (M6Rows081.chainCheck_append m6_rows081_2_16 (m6_rows081_2_24) (13687 : ℤ) (2560 : ℕ) (endVals (13687 : ℤ) (2560 : ℕ)) m6_rows081_2_16_check m6_rows081_2_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
