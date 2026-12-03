/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment040

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentEntry048 :
    QI.subset (momentComp 48) (momentTable.getD 48 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix049 : tableOK momentTable momentComp 49 = true :=
  tableOK_step momentTable momentComp 48 momentPrefix048 momentEntry048


end Li2Lean.P0.CA.Pinned.Root084Moments

end
