/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos072

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry080 :
    QI.subset (cosEnc 80) (cosTable.getD 80 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix081 : tableOK cosTable cosEnc 81 = true :=
  tableOK_step cosTable cosEnc 80 cosPrefix080 cosEntry080

theorem cosEntry081 :
    QI.subset (cosEnc 81) (cosTable.getD 81 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix082 : tableOK cosTable cosEnc 82 = true :=
  tableOK_step cosTable cosEnc 81 cosPrefix081 cosEntry081

theorem cosEntry082 :
    QI.subset (cosEnc 82) (cosTable.getD 82 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix083 : tableOK cosTable cosEnc 83 = true :=
  tableOK_step cosTable cosEnc 82 cosPrefix082 cosEntry082

theorem cosEntry083 :
    QI.subset (cosEnc 83) (cosTable.getD 83 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix084 : tableOK cosTable cosEnc 84 = true :=
  tableOK_step cosTable cosEnc 83 cosPrefix083 cosEntry083

theorem cosEntry084 :
    QI.subset (cosEnc 84) (cosTable.getD 84 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix085 : tableOK cosTable cosEnc 85 = true :=
  tableOK_step cosTable cosEnc 84 cosPrefix084 cosEntry084

theorem cosEntry085 :
    QI.subset (cosEnc 85) (cosTable.getD 85 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix086 : tableOK cosTable cosEnc 86 = true :=
  tableOK_step cosTable cosEnc 85 cosPrefix085 cosEntry085

theorem cosEntry086 :
    QI.subset (cosEnc 86) (cosTable.getD 86 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix087 : tableOK cosTable cosEnc 87 = true :=
  tableOK_step cosTable cosEnc 86 cosPrefix086 cosEntry086

theorem cosEntry087 :
    QI.subset (cosEnc 87) (cosTable.getD 87 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix088 : tableOK cosTable cosEnc 88 = true :=
  tableOK_step cosTable cosEnc 87 cosPrefix087 cosEntry087


end Li2Lean.P0.CA.Pinned.Root084Moments

end
