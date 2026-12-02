/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment024

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentEntry032 :
    QI.subset (momentComp 32) (momentTable.getD 32 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix033 : tableOK momentTable momentComp 33 = true :=
  tableOK_step momentTable momentComp 32 momentPrefix032 momentEntry032

theorem momentEntry033 :
    QI.subset (momentComp 33) (momentTable.getD 33 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix034 : tableOK momentTable momentComp 34 = true :=
  tableOK_step momentTable momentComp 33 momentPrefix033 momentEntry033

theorem momentEntry034 :
    QI.subset (momentComp 34) (momentTable.getD 34 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix035 : tableOK momentTable momentComp 35 = true :=
  tableOK_step momentTable momentComp 34 momentPrefix034 momentEntry034

theorem momentEntry035 :
    QI.subset (momentComp 35) (momentTable.getD 35 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix036 : tableOK momentTable momentComp 36 = true :=
  tableOK_step momentTable momentComp 35 momentPrefix035 momentEntry035

theorem momentEntry036 :
    QI.subset (momentComp 36) (momentTable.getD 36 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix037 : tableOK momentTable momentComp 37 = true :=
  tableOK_step momentTable momentComp 36 momentPrefix036 momentEntry036

theorem momentEntry037 :
    QI.subset (momentComp 37) (momentTable.getD 37 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix038 : tableOK momentTable momentComp 38 = true :=
  tableOK_step momentTable momentComp 37 momentPrefix037 momentEntry037

theorem momentEntry038 :
    QI.subset (momentComp 38) (momentTable.getD 38 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix039 : tableOK momentTable momentComp 39 = true :=
  tableOK_step momentTable momentComp 38 momentPrefix038 momentEntry038

theorem momentEntry039 :
    QI.subset (momentComp 39) (momentTable.getD 39 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix040 : tableOK momentTable momentComp 40 = true :=
  tableOK_step momentTable momentComp 39 momentPrefix039 momentEntry039


end Li2Lean.P0.CA.Pinned.Root084Moments

end
