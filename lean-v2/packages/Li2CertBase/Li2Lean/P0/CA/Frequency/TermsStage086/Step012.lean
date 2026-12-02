/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Frequency.TermsStage086.Data012
public import Li2Lean.P0.CA.Frequency.TermsStage086.Data013

@[expose] public section

namespace Li2Lean.P0.CA.Frequency.TermsStage086

theorem step012 :
    input012.foldl (fun acc p => insertTerm p acc) state012 =
      state013 := by
  decide +kernel

end Li2Lean.P0.CA.Frequency.TermsStage086

end
