/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment016

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentEntry024 :
    QI.subset (momentComp 24) (momentTable.getD 24 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix025 : tableOK momentTable momentComp 25 = true :=
  tableOK_step momentTable momentComp 24 momentPrefix024 momentEntry024

theorem momentEntry025 :
    QI.subset (momentComp 25) (momentTable.getD 25 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix026 : tableOK momentTable momentComp 26 = true :=
  tableOK_step momentTable momentComp 25 momentPrefix025 momentEntry025

theorem momentEntry026 :
    QI.subset (momentComp 26) (momentTable.getD 26 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix027 : tableOK momentTable momentComp 27 = true :=
  tableOK_step momentTable momentComp 26 momentPrefix026 momentEntry026

theorem momentEntry027 :
    QI.subset (momentComp 27) (momentTable.getD 27 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix028 : tableOK momentTable momentComp 28 = true :=
  tableOK_step momentTable momentComp 27 momentPrefix027 momentEntry027

theorem momentEntry028 :
    QI.subset (momentComp 28) (momentTable.getD 28 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix029 : tableOK momentTable momentComp 29 = true :=
  tableOK_step momentTable momentComp 28 momentPrefix028 momentEntry028

theorem momentEntry029 :
    QI.subset (momentComp 29) (momentTable.getD 29 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix030 : tableOK momentTable momentComp 30 = true :=
  tableOK_step momentTable momentComp 29 momentPrefix029 momentEntry029

theorem momentEntry030 :
    QI.subset (momentComp 30) (momentTable.getD 30 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix031 : tableOK momentTable momentComp 31 = true :=
  tableOK_step momentTable momentComp 30 momentPrefix030 momentEntry030

theorem momentEntry031 :
    QI.subset (momentComp 31) (momentTable.getD 31 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix032 : tableOK momentTable momentComp 32 = true :=
  tableOK_step momentTable momentComp 31 momentPrefix031 momentEntry031


end Li2Lean.P0.CA.Pinned.Root084Moments

end
