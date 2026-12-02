/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows096.rows096_3.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows096.rows096_3.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows096.rows096_3.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows096.rows096_3.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows096_3_layout : (m6_rows096_3_00 ++ (m6_rows096_3_08 ++ (m6_rows096_3_16 ++ (m6_rows096_3_24)))) = rows096_3 := rfl

theorem rows096_3_check : shardCheck rows096_3 = true := by
  change chainCheck rows096_3 (7993 : ℤ) (1280 : ℕ) (endVals (7993 : ℤ) (1280 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (7993 : ℤ) (1280 : ℕ) (endVals (7993 : ℤ) (1280 : ℕ)) = true) m6_rows096_3_layout) (M6Rows096.chainCheck_append m6_rows096_3_00 (m6_rows096_3_08 ++ (m6_rows096_3_16 ++ (m6_rows096_3_24))) (7993 : ℤ) (1280 : ℕ) (endVals (7993 : ℤ) (1280 : ℕ)) m6_rows096_3_00_check (M6Rows096.chainCheck_append m6_rows096_3_08 (m6_rows096_3_16 ++ (m6_rows096_3_24)) (31991 : ℤ) (5120 : ℕ) (endVals (31991 : ℤ) (5120 : ℕ)) m6_rows096_3_08_check (M6Rows096.chainCheck_append m6_rows096_3_16 (m6_rows096_3_24) (3201 : ℤ) (512 : ℕ) (endVals (3201 : ℤ) (512 : ℕ)) m6_rows096_3_16_check m6_rows096_3_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
