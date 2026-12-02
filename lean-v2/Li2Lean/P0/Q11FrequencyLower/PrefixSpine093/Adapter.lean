/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.Q11FrequencyPenaltyRowsAgy
public import Li2Lean.P0.Q11FrequencyLower.PrefixSpine093.Bridge

@[expose] public section
namespace Li2Lean.P0.Q11Data.PrefixSpine093
open Li2Lean.P0.CA.Frequency

theorem original_terms_eq :
    Li2Lean.P0.Q11Data.q11FrequencyTermsIWeighted = q11FrequencyTermsIWeighted := by
  rfl

theorem original_end_eq (p : ℤ) (q : ℕ) :
    Li2Lean.P0.Q11Data.q11EndValsWeighted p q = q11EndValsWeighted p q := by
  rfl

theorem original_lower_eq (ln : ℤ) (ld : ℕ) (hn : ℤ) (hd : ℕ)
    (vl vh : List ℤ) :
    Li2Lean.P0.Q11Data.q11RowLowerVWeightedTight ln ld hn hd vl vh =
      q11RowLowerVWeightedTight ln ld hn hd vl vh := by
  rfl

theorem original_chain_eq (rows : List RowI) (ln : ℤ) (ld : ℕ) (vl : List ℤ) :
    Li2Lean.P0.Q11Data.q11ChainCheckWeightedTight rows ln ld vl =
      q11ChainCheckWeightedTight rows ln ld vl := by
  induction rows generalizing ln ld vl with
  | nil => rfl
  | cons r rs ih =>
      simp only [Li2Lean.P0.Q11Data.q11ChainCheckWeightedTight,
        Li2Lean.P0.Q11Data.PrefixSpine093.q11ChainCheckWeightedTight,
        original_end_eq, original_lower_eq, ih]

theorem original_shard_eq (rows : List RowI) :
    Li2Lean.P0.Q11Data.q11ShardCheckWeightedTight rows =
      q11ShardCheckWeightedTight rows := by
  cases rows with
  | nil => rfl
  | cons r rs =>
      simp only [Li2Lean.P0.Q11Data.q11ShardCheckWeightedTight,
        Li2Lean.P0.Q11Data.PrefixSpine093.q11ShardCheckWeightedTight,
        original_end_eq, original_chain_eq]

end Li2Lean.P0.Q11Data.PrefixSpine093
end
