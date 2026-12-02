/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.BridgeCore

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentPrefix000 : tableOK momentTable momentComp 0 = true :=
  tableOK_zero momentTable momentComp

theorem momentEntry000 :
    QI.subset (momentComp 0) (momentTable.getD 0 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix001 : tableOK momentTable momentComp 1 = true :=
  tableOK_step momentTable momentComp 0 momentPrefix000 momentEntry000

theorem momentEntry001 :
    QI.subset (momentComp 1) (momentTable.getD 1 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix002 : tableOK momentTable momentComp 2 = true :=
  tableOK_step momentTable momentComp 1 momentPrefix001 momentEntry001

theorem momentEntry002 :
    QI.subset (momentComp 2) (momentTable.getD 2 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix003 : tableOK momentTable momentComp 3 = true :=
  tableOK_step momentTable momentComp 2 momentPrefix002 momentEntry002

theorem momentEntry003 :
    QI.subset (momentComp 3) (momentTable.getD 3 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix004 : tableOK momentTable momentComp 4 = true :=
  tableOK_step momentTable momentComp 3 momentPrefix003 momentEntry003

theorem momentEntry004 :
    QI.subset (momentComp 4) (momentTable.getD 4 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix005 : tableOK momentTable momentComp 5 = true :=
  tableOK_step momentTable momentComp 4 momentPrefix004 momentEntry004

theorem momentEntry005 :
    QI.subset (momentComp 5) (momentTable.getD 5 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix006 : tableOK momentTable momentComp 6 = true :=
  tableOK_step momentTable momentComp 5 momentPrefix005 momentEntry005

theorem momentEntry006 :
    QI.subset (momentComp 6) (momentTable.getD 6 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix007 : tableOK momentTable momentComp 7 = true :=
  tableOK_step momentTable momentComp 6 momentPrefix006 momentEntry006

theorem momentEntry007 :
    QI.subset (momentComp 7) (momentTable.getD 7 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix008 : tableOK momentTable momentComp 8 = true :=
  tableOK_step momentTable momentComp 7 momentPrefix007 momentEntry007


end Li2Lean.P0.CA.Pinned.Root084Moments

end
