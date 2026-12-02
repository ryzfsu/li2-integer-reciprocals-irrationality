/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_1.Chunk00
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_1.Chunk08
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_1.Chunk16
public import Li2Lean.P0.CA.Frequency.Data.M6Root112.Rows081.rows081_1.Chunk24

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000
namespace Li2Lean.P0.CA.Frequency.Data
open Li2Lean.F_L8 Li2Lean.P0.CA.Frequency

theorem m6_rows081_1_layout : (m6_rows081_1_00 ++ (m6_rows081_1_08 ++ (m6_rows081_1_16 ++ (m6_rows081_1_24)))) = rows081_1 := rfl

theorem rows081_1_check : shardCheck rows081_1 = true := by
  change chainCheck rows081_1 (1363 : ℤ) (256 : ℕ) (endVals (1363 : ℤ) (256 : ℕ)) = true
  exact Eq.mp (congrArg (fun rs => chainCheck rs (1363 : ℤ) (256 : ℕ) (endVals (1363 : ℤ) (256 : ℕ)) = true) m6_rows081_1_layout) (M6Rows081.chainCheck_append m6_rows081_1_00 (m6_rows081_1_08 ++ (m6_rows081_1_16 ++ (m6_rows081_1_24))) (1363 : ℤ) (256 : ℕ) (endVals (1363 : ℤ) (256 : ℕ)) m6_rows081_1_00_check (M6Rows081.chainCheck_append m6_rows081_1_08 (m6_rows081_1_16 ++ (m6_rows081_1_24)) (27279 : ℤ) (5120 : ℕ) (endVals (27279 : ℤ) (5120 : ℕ)) m6_rows081_1_08_check (M6Rows081.chainCheck_append m6_rows081_1_16 (m6_rows081_1_24) (13649 : ℤ) (2560 : ℕ) (endVals (13649 : ℤ) (2560 : ℕ)) m6_rows081_1_16_check m6_rows081_1_24_check)))

end Li2Lean.P0.CA.Frequency.Data
end
