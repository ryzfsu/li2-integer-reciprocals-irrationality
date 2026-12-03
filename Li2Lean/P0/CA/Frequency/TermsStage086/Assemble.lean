/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.TermsStage086.RawLiteral
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step000
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step001
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step002
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step003
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step004
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step005
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step006
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step007
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step008
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step009
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step010
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step011
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step012
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step013
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step014
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step015
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step016
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step017
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step018
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step019
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step020
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step021
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step022
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step023
public import Li2Lean.P0.CA.Frequency.TermsStage086.Step024

@[expose] public section

namespace Li2Lean.P0.CA.Frequency.TermsStage086

theorem filtered086 :
    state025.filter (fun p => decide (p.1 ≠ 0)) = freqTerms := by
  decide +kernel

theorem merged086 : mergeTerms rawTerms = freqTerms := by
  unfold mergeTerms
  rw [raw_literal086]
  simp only [List.foldl_append]
  change (input024.foldl (fun acc p => insertTerm p acc) (input023.foldl (fun acc p => insertTerm p acc) (input022.foldl (fun acc p => insertTerm p acc) (input021.foldl (fun acc p => insertTerm p acc) (input020.foldl (fun acc p => insertTerm p acc) (input019.foldl (fun acc p => insertTerm p acc) (input018.foldl (fun acc p => insertTerm p acc) (input017.foldl (fun acc p => insertTerm p acc) (input016.foldl (fun acc p => insertTerm p acc) (input015.foldl (fun acc p => insertTerm p acc) (input014.foldl (fun acc p => insertTerm p acc) (input013.foldl (fun acc p => insertTerm p acc) (input012.foldl (fun acc p => insertTerm p acc) (input011.foldl (fun acc p => insertTerm p acc) (input010.foldl (fun acc p => insertTerm p acc) (input009.foldl (fun acc p => insertTerm p acc) (input008.foldl (fun acc p => insertTerm p acc) (input007.foldl (fun acc p => insertTerm p acc) (input006.foldl (fun acc p => insertTerm p acc) (input005.foldl (fun acc p => insertTerm p acc) (input004.foldl (fun acc p => insertTerm p acc) (input003.foldl (fun acc p => insertTerm p acc) (input002.foldl (fun acc p => insertTerm p acc) (input001.foldl (fun acc p => insertTerm p acc) (input000.foldl (fun acc p => insertTerm p acc) (state000)))))))))))))))))))))))))).filter (fun p => decide (p.1 ≠ 0)) = freqTerms
  rw [step000, step001, step002, step003, step004, step005, step006, step007, step008, step009, step010, step011, step012, step013, step014, step015, step016, step017, step018, step019, step020, step021, step022, step023, step024, filtered086]

end Li2Lean.P0.CA.Frequency.TermsStage086

end
