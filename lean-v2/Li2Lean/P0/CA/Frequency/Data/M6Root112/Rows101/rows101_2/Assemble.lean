/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows101.rows101_2.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows101.rows101_2.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows101.rows101_2.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows101.rows101_2.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows101_2_layout : (m6_rows101_2_00 ++ (m6_rows101_2_08 ++ (m6_rows101_2_16 ++ (m6_rows101_2_24)))) = rows101_2 := rfl

theorem rows101_2_check : shardCheck rows101_2 = true := by
  change chainCheck rows101_2 (4177 : ℤ) (640 : ℕ) (endVals (4177 : ℤ) (640 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (4177 : ℤ) (640 : ℕ) (endVals (4177 : ℤ) (640 : ℕ)) = true) m6_rows101_2_layout) (M6Rows101.chainCheck_append m6_rows101_2_00 (m6_rows101_2_08 ++ (m6_rows101_2_16 ++ (m6_rows101_2_24))) (4177 : ℤ) (640 : ℕ) (endVals (4177 : ℤ) (640 : ℕ)) m6_rows101_2_00_check (M6Rows101.chainCheck_append m6_rows101_2_08 (m6_rows101_2_16 ++ (m6_rows101_2_24)) (6687 : ℤ) (1024 : ℕ) (endVals (6687 : ℤ) (1024 : ℕ)) m6_rows101_2_08_check (M6Rows101.chainCheck_append m6_rows101_2_16 (m6_rows101_2_24) (16727 : ℤ) (2560 : ℕ) (endVals (16727 : ℤ) (2560 : ℕ)) m6_rows101_2_16_check m6_rows101_2_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
