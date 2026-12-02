/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment000

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentEntry008 :
    QI.subset (momentComp 8) (momentTable.getD 8 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix009 : tableOK momentTable momentComp 9 = true :=
  tableOK_step momentTable momentComp 8 momentPrefix008 momentEntry008

theorem momentEntry009 :
    QI.subset (momentComp 9) (momentTable.getD 9 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix010 : tableOK momentTable momentComp 10 = true :=
  tableOK_step momentTable momentComp 9 momentPrefix009 momentEntry009

theorem momentEntry010 :
    QI.subset (momentComp 10) (momentTable.getD 10 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix011 : tableOK momentTable momentComp 11 = true :=
  tableOK_step momentTable momentComp 10 momentPrefix010 momentEntry010

theorem momentEntry011 :
    QI.subset (momentComp 11) (momentTable.getD 11 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix012 : tableOK momentTable momentComp 12 = true :=
  tableOK_step momentTable momentComp 11 momentPrefix011 momentEntry011

theorem momentEntry012 :
    QI.subset (momentComp 12) (momentTable.getD 12 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix013 : tableOK momentTable momentComp 13 = true :=
  tableOK_step momentTable momentComp 12 momentPrefix012 momentEntry012

theorem momentEntry013 :
    QI.subset (momentComp 13) (momentTable.getD 13 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix014 : tableOK momentTable momentComp 14 = true :=
  tableOK_step momentTable momentComp 13 momentPrefix013 momentEntry013

theorem momentEntry014 :
    QI.subset (momentComp 14) (momentTable.getD 14 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix015 : tableOK momentTable momentComp 15 = true :=
  tableOK_step momentTable momentComp 14 momentPrefix014 momentEntry014

theorem momentEntry015 :
    QI.subset (momentComp 15) (momentTable.getD 15 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix016 : tableOK momentTable momentComp 16 = true :=
  tableOK_step momentTable momentComp 15 momentPrefix015 momentEntry015


end Li2Lean.P0.CA.Pinned.Root084Moments

end
