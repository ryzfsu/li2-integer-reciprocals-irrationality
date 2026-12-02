/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows099.rows099_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows099.rows099_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows099.rows099_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows099.rows099_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows099_1_layout : (m6_rows099_1_00 ++ (m6_rows099_1_08 ++ (m6_rows099_1_16 ++ (m6_rows099_1_24)))) = rows099_1 := rfl

theorem rows099_1_check : shardCheck rows099_1 = true := by
  change chainCheck rows099_1 (8183 : ℤ) (1280 : ℕ) (endVals (8183 : ℤ) (1280 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (8183 : ℤ) (1280 : ℕ) (endVals (8183 : ℤ) (1280 : ℕ)) = true) m6_rows099_1_layout) (M6Rows099.chainCheck_append m6_rows099_1_00 (m6_rows099_1_08 ++ (m6_rows099_1_16 ++ (m6_rows099_1_24))) (8183 : ℤ) (1280 : ℕ) (endVals (8183 : ℤ) (1280 : ℕ)) m6_rows099_1_00_check (M6Rows099.chainCheck_append m6_rows099_1_08 (m6_rows099_1_16 ++ (m6_rows099_1_24)) (32751 : ℤ) (5120 : ℕ) (endVals (32751 : ℤ) (5120 : ℕ)) m6_rows099_1_08_check (M6Rows099.chainCheck_append m6_rows099_1_16 (m6_rows099_1_24) (3277 : ℤ) (512 : ℕ) (endVals (3277 : ℤ) (512 : ℕ)) m6_rows099_1_16_check m6_rows099_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
