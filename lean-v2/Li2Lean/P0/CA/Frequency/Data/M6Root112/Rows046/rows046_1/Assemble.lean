/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows046.rows046_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows046.rows046_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows046.rows046_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows046.rows046_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows046_1_layout : (m6_rows046_1_00 ++ (m6_rows046_1_08 ++ (m6_rows046_1_16 ++ (m6_rows046_1_24)))) = rows046_1 := rfl

theorem rows046_1_check : shardCheck rows046_1 = true := by
  change chainCheck rows046_1 (831 : ℤ) (256 : ℕ) (endVals (831 : ℤ) (256 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (831 : ℤ) (256 : ℕ) (endVals (831 : ℤ) (256 : ℕ)) = true) m6_rows046_1_layout) (M6Rows046.chainCheck_append m6_rows046_1_00 (m6_rows046_1_08 ++ (m6_rows046_1_16 ++ (m6_rows046_1_24))) (831 : ℤ) (256 : ℕ) (endVals (831 : ℤ) (256 : ℕ)) m6_rows046_1_00_check (M6Rows046.chainCheck_append m6_rows046_1_08 (m6_rows046_1_16 ++ (m6_rows046_1_24)) (16639 : ℤ) (5120 : ℕ) (endVals (16639 : ℤ) (5120 : ℕ)) m6_rows046_1_08_check (M6Rows046.chainCheck_append m6_rows046_1_16 (m6_rows046_1_24) (8329 : ℤ) (2560 : ℕ) (endVals (8329 : ℤ) (2560 : ℕ)) m6_rows046_1_16_check m6_rows046_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
