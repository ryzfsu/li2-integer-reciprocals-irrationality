/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos080

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry088 :
    QI.subset (cosEnc 88) (cosTable.getD 88 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix089 : tableOK cosTable cosEnc 89 = true :=
  tableOK_step cosTable cosEnc 88 cosPrefix088 cosEntry088

theorem cosEntry089 :
    QI.subset (cosEnc 89) (cosTable.getD 89 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix090 : tableOK cosTable cosEnc 90 = true :=
  tableOK_step cosTable cosEnc 89 cosPrefix089 cosEntry089

theorem cosEntry090 :
    QI.subset (cosEnc 90) (cosTable.getD 90 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix091 : tableOK cosTable cosEnc 91 = true :=
  tableOK_step cosTable cosEnc 90 cosPrefix090 cosEntry090

theorem cosEntry091 :
    QI.subset (cosEnc 91) (cosTable.getD 91 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix092 : tableOK cosTable cosEnc 92 = true :=
  tableOK_step cosTable cosEnc 91 cosPrefix091 cosEntry091

theorem cosEntry092 :
    QI.subset (cosEnc 92) (cosTable.getD 92 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix093 : tableOK cosTable cosEnc 93 = true :=
  tableOK_step cosTable cosEnc 92 cosPrefix092 cosEntry092

theorem cosEntry093 :
    QI.subset (cosEnc 93) (cosTable.getD 93 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix094 : tableOK cosTable cosEnc 94 = true :=
  tableOK_step cosTable cosEnc 93 cosPrefix093 cosEntry093

theorem cosEntry094 :
    QI.subset (cosEnc 94) (cosTable.getD 94 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix095 : tableOK cosTable cosEnc 95 = true :=
  tableOK_step cosTable cosEnc 94 cosPrefix094 cosEntry094

theorem cosEntry095 :
    QI.subset (cosEnc 95) (cosTable.getD 95 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix096 : tableOK cosTable cosEnc 96 = true :=
  tableOK_step cosTable cosEnc 95 cosPrefix095 cosEntry095


end Li2Lean.P0.CA.Pinned.Root084Moments

end
