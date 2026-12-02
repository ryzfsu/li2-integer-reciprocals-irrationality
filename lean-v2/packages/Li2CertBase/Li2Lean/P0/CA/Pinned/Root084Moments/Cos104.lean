/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos096

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry104 :
    QI.subset (cosEnc 104) (cosTable.getD 104 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix105 : tableOK cosTable cosEnc 105 = true :=
  tableOK_step cosTable cosEnc 104 cosPrefix104 cosEntry104

theorem cosEntry105 :
    QI.subset (cosEnc 105) (cosTable.getD 105 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix106 : tableOK cosTable cosEnc 106 = true :=
  tableOK_step cosTable cosEnc 105 cosPrefix105 cosEntry105

theorem cosEntry106 :
    QI.subset (cosEnc 106) (cosTable.getD 106 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix107 : tableOK cosTable cosEnc 107 = true :=
  tableOK_step cosTable cosEnc 106 cosPrefix106 cosEntry106

theorem cosEntry107 :
    QI.subset (cosEnc 107) (cosTable.getD 107 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix108 : tableOK cosTable cosEnc 108 = true :=
  tableOK_step cosTable cosEnc 107 cosPrefix107 cosEntry107

theorem cosEntry108 :
    QI.subset (cosEnc 108) (cosTable.getD 108 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix109 : tableOK cosTable cosEnc 109 = true :=
  tableOK_step cosTable cosEnc 108 cosPrefix108 cosEntry108

theorem cosEntry109 :
    QI.subset (cosEnc 109) (cosTable.getD 109 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix110 : tableOK cosTable cosEnc 110 = true :=
  tableOK_step cosTable cosEnc 109 cosPrefix109 cosEntry109

theorem cosEntry110 :
    QI.subset (cosEnc 110) (cosTable.getD 110 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix111 : tableOK cosTable cosEnc 111 = true :=
  tableOK_step cosTable cosEnc 110 cosPrefix110 cosEntry110

theorem cosEntry111 :
    QI.subset (cosEnc 111) (cosTable.getD 111 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix112 : tableOK cosTable cosEnc 112 = true :=
  tableOK_step cosTable cosEnc 111 cosPrefix111 cosEntry111


end Li2Lean.P0.CA.Pinned.Root084Moments

end
