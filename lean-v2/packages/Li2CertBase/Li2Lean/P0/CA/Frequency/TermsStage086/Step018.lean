/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.TermsStage086.Data018
public import Li2Lean.P0.CA.Frequency.TermsStage086.Data019

@[expose] public section

namespace Li2Lean.P0.CA.Frequency.TermsStage086

theorem step018 :
    input018.foldl (fun acc p => insertTerm p acc) state018 =
      state019 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency.TermsStage086

end
