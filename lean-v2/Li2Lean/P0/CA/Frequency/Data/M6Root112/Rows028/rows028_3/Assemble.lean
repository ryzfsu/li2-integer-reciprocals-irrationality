/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows028.rows028_3.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows028.rows028_3.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows028.rows028_3.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows028.rows028_3.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows028_3_layout : (m6_rows028_3_00 ++ (m6_rows028_3_08 ++ (m6_rows028_3_16 ++ (m6_rows028_3_24)))) = rows028_3 := rfl

theorem rows028_3_check : shardCheck rows028_3 = true := by
  change chainCheck rows028_3 (565 : ℤ) (256 : ℕ) (endVals (565 : ℤ) (256 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (565 : ℤ) (256 : ℕ) (endVals (565 : ℤ) (256 : ℕ)) = true) m6_rows028_3_layout) (M6Rows028.chainCheck_append m6_rows028_3_00 (m6_rows028_3_08 ++ (m6_rows028_3_16 ++ (m6_rows028_3_24))) (565 : ℤ) (256 : ℕ) (endVals (565 : ℤ) (256 : ℕ)) m6_rows028_3_00_check (M6Rows028.chainCheck_append m6_rows028_3_08 (m6_rows028_3_16 ++ (m6_rows028_3_24)) (11319 : ℤ) (5120 : ℕ) (endVals (11319 : ℤ) (5120 : ℕ)) m6_rows028_3_08_check (M6Rows028.chainCheck_append m6_rows028_3_16 (m6_rows028_3_24) (5669 : ℤ) (2560 : ℕ) (endVals (5669 : ℤ) (2560 : ℕ)) m6_rows028_3_16_check m6_rows028_3_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
