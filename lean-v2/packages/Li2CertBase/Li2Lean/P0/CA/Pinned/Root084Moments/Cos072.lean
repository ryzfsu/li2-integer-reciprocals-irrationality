/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos064

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry072 :
    QI.subset (cosEnc 72) (cosTable.getD 72 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix073 : tableOK cosTable cosEnc 73 = true :=
  tableOK_step cosTable cosEnc 72 cosPrefix072 cosEntry072

theorem cosEntry073 :
    QI.subset (cosEnc 73) (cosTable.getD 73 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix074 : tableOK cosTable cosEnc 74 = true :=
  tableOK_step cosTable cosEnc 73 cosPrefix073 cosEntry073

theorem cosEntry074 :
    QI.subset (cosEnc 74) (cosTable.getD 74 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix075 : tableOK cosTable cosEnc 75 = true :=
  tableOK_step cosTable cosEnc 74 cosPrefix074 cosEntry074

theorem cosEntry075 :
    QI.subset (cosEnc 75) (cosTable.getD 75 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix076 : tableOK cosTable cosEnc 76 = true :=
  tableOK_step cosTable cosEnc 75 cosPrefix075 cosEntry075

theorem cosEntry076 :
    QI.subset (cosEnc 76) (cosTable.getD 76 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix077 : tableOK cosTable cosEnc 77 = true :=
  tableOK_step cosTable cosEnc 76 cosPrefix076 cosEntry076

theorem cosEntry077 :
    QI.subset (cosEnc 77) (cosTable.getD 77 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix078 : tableOK cosTable cosEnc 78 = true :=
  tableOK_step cosTable cosEnc 77 cosPrefix077 cosEntry077

theorem cosEntry078 :
    QI.subset (cosEnc 78) (cosTable.getD 78 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix079 : tableOK cosTable cosEnc 79 = true :=
  tableOK_step cosTable cosEnc 78 cosPrefix078 cosEntry078

theorem cosEntry079 :
    QI.subset (cosEnc 79) (cosTable.getD 79 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix080 : tableOK cosTable cosEnc 80 = true :=
  tableOK_step cosTable cosEnc 79 cosPrefix079 cosEntry079


end Li2Lean.P0.CA.Pinned.Root084Moments

end
