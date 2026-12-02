/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos032

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry040 :
    QI.subset (cosEnc 40) (cosTable.getD 40 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix041 : tableOK cosTable cosEnc 41 = true :=
  tableOK_step cosTable cosEnc 40 cosPrefix040 cosEntry040

theorem cosEntry041 :
    QI.subset (cosEnc 41) (cosTable.getD 41 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix042 : tableOK cosTable cosEnc 42 = true :=
  tableOK_step cosTable cosEnc 41 cosPrefix041 cosEntry041

theorem cosEntry042 :
    QI.subset (cosEnc 42) (cosTable.getD 42 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix043 : tableOK cosTable cosEnc 43 = true :=
  tableOK_step cosTable cosEnc 42 cosPrefix042 cosEntry042

theorem cosEntry043 :
    QI.subset (cosEnc 43) (cosTable.getD 43 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix044 : tableOK cosTable cosEnc 44 = true :=
  tableOK_step cosTable cosEnc 43 cosPrefix043 cosEntry043

theorem cosEntry044 :
    QI.subset (cosEnc 44) (cosTable.getD 44 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix045 : tableOK cosTable cosEnc 45 = true :=
  tableOK_step cosTable cosEnc 44 cosPrefix044 cosEntry044

theorem cosEntry045 :
    QI.subset (cosEnc 45) (cosTable.getD 45 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix046 : tableOK cosTable cosEnc 46 = true :=
  tableOK_step cosTable cosEnc 45 cosPrefix045 cosEntry045

theorem cosEntry046 :
    QI.subset (cosEnc 46) (cosTable.getD 46 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix047 : tableOK cosTable cosEnc 47 = true :=
  tableOK_step cosTable cosEnc 46 cosPrefix046 cosEntry046

theorem cosEntry047 :
    QI.subset (cosEnc 47) (cosTable.getD 47 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix048 : tableOK cosTable cosEnc 48 = true :=
  tableOK_step cosTable cosEnc 47 cosPrefix047 cosEntry047


end Li2Lean.P0.CA.Pinned.Root084Moments

end
