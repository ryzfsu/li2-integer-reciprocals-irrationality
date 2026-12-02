/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos024

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry032 :
    QI.subset (cosEnc 32) (cosTable.getD 32 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix033 : tableOK cosTable cosEnc 33 = true :=
  tableOK_step cosTable cosEnc 32 cosPrefix032 cosEntry032

theorem cosEntry033 :
    QI.subset (cosEnc 33) (cosTable.getD 33 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix034 : tableOK cosTable cosEnc 34 = true :=
  tableOK_step cosTable cosEnc 33 cosPrefix033 cosEntry033

theorem cosEntry034 :
    QI.subset (cosEnc 34) (cosTable.getD 34 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix035 : tableOK cosTable cosEnc 35 = true :=
  tableOK_step cosTable cosEnc 34 cosPrefix034 cosEntry034

theorem cosEntry035 :
    QI.subset (cosEnc 35) (cosTable.getD 35 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix036 : tableOK cosTable cosEnc 36 = true :=
  tableOK_step cosTable cosEnc 35 cosPrefix035 cosEntry035

theorem cosEntry036 :
    QI.subset (cosEnc 36) (cosTable.getD 36 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix037 : tableOK cosTable cosEnc 37 = true :=
  tableOK_step cosTable cosEnc 36 cosPrefix036 cosEntry036

theorem cosEntry037 :
    QI.subset (cosEnc 37) (cosTable.getD 37 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix038 : tableOK cosTable cosEnc 38 = true :=
  tableOK_step cosTable cosEnc 37 cosPrefix037 cosEntry037

theorem cosEntry038 :
    QI.subset (cosEnc 38) (cosTable.getD 38 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix039 : tableOK cosTable cosEnc 39 = true :=
  tableOK_step cosTable cosEnc 38 cosPrefix038 cosEntry038

theorem cosEntry039 :
    QI.subset (cosEnc 39) (cosTable.getD 39 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix040 : tableOK cosTable cosEnc 40 = true :=
  tableOK_step cosTable cosEnc 39 cosPrefix039 cosEntry039


end Li2Lean.P0.CA.Pinned.Root084Moments

end
