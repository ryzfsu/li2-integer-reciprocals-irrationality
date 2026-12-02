/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Moment032

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem momentEntry040 :
    QI.subset (momentComp 40) (momentTable.getD 40 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix041 : tableOK momentTable momentComp 41 = true :=
  tableOK_step momentTable momentComp 40 momentPrefix040 momentEntry040

theorem momentEntry041 :
    QI.subset (momentComp 41) (momentTable.getD 41 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix042 : tableOK momentTable momentComp 42 = true :=
  tableOK_step momentTable momentComp 41 momentPrefix041 momentEntry041

theorem momentEntry042 :
    QI.subset (momentComp 42) (momentTable.getD 42 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix043 : tableOK momentTable momentComp 43 = true :=
  tableOK_step momentTable momentComp 42 momentPrefix042 momentEntry042

theorem momentEntry043 :
    QI.subset (momentComp 43) (momentTable.getD 43 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix044 : tableOK momentTable momentComp 44 = true :=
  tableOK_step momentTable momentComp 43 momentPrefix043 momentEntry043

theorem momentEntry044 :
    QI.subset (momentComp 44) (momentTable.getD 44 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix045 : tableOK momentTable momentComp 45 = true :=
  tableOK_step momentTable momentComp 44 momentPrefix044 momentEntry044

theorem momentEntry045 :
    QI.subset (momentComp 45) (momentTable.getD 45 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix046 : tableOK momentTable momentComp 46 = true :=
  tableOK_step momentTable momentComp 45 momentPrefix045 momentEntry045

theorem momentEntry046 :
    QI.subset (momentComp 46) (momentTable.getD 46 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix047 : tableOK momentTable momentComp 47 = true :=
  tableOK_step momentTable momentComp 46 momentPrefix046 momentEntry046

theorem momentEntry047 :
    QI.subset (momentComp 47) (momentTable.getD 47 ⟨0, 0⟩) = true := by
  decide +kernel

theorem momentPrefix048 : tableOK momentTable momentComp 48 = true :=
  tableOK_step momentTable momentComp 47 momentPrefix047 momentEntry047


end Li2Lean.P0.CA.Pinned.Root084Moments

end
