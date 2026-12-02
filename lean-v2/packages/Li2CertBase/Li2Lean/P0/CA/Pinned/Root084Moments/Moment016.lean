/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment008

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentEntry016 :
    QI.subset (momentComp 16) (momentTable.getD 16 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix017 : tableOK momentTable momentComp 17 = true :=
  tableOK_step momentTable momentComp 16 momentPrefix016 momentEntry016

theorem momentEntry017 :
    QI.subset (momentComp 17) (momentTable.getD 17 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix018 : tableOK momentTable momentComp 18 = true :=
  tableOK_step momentTable momentComp 17 momentPrefix017 momentEntry017

theorem momentEntry018 :
    QI.subset (momentComp 18) (momentTable.getD 18 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix019 : tableOK momentTable momentComp 19 = true :=
  tableOK_step momentTable momentComp 18 momentPrefix018 momentEntry018

theorem momentEntry019 :
    QI.subset (momentComp 19) (momentTable.getD 19 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix020 : tableOK momentTable momentComp 20 = true :=
  tableOK_step momentTable momentComp 19 momentPrefix019 momentEntry019

theorem momentEntry020 :
    QI.subset (momentComp 20) (momentTable.getD 20 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix021 : tableOK momentTable momentComp 21 = true :=
  tableOK_step momentTable momentComp 20 momentPrefix020 momentEntry020

theorem momentEntry021 :
    QI.subset (momentComp 21) (momentTable.getD 21 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix022 : tableOK momentTable momentComp 22 = true :=
  tableOK_step momentTable momentComp 21 momentPrefix021 momentEntry021

theorem momentEntry022 :
    QI.subset (momentComp 22) (momentTable.getD 22 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix023 : tableOK momentTable momentComp 23 = true :=
  tableOK_step momentTable momentComp 22 momentPrefix022 momentEntry022

theorem momentEntry023 :
    QI.subset (momentComp 23) (momentTable.getD 23 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix024 : tableOK momentTable momentComp 24 = true :=
  tableOK_step momentTable momentComp 23 momentPrefix023 momentEntry023


end Li2Lean.P0.CA.Pinned.Root084Moments

end
