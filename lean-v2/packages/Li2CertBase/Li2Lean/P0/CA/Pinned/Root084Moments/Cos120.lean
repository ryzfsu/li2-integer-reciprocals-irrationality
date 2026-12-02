/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos112

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry120 :
    QI.subset (cosEnc 120) (cosTable.getD 120 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix121 : tableOK cosTable cosEnc 121 = true :=
  tableOK_step cosTable cosEnc 120 cosPrefix120 cosEntry120

theorem cosEntry121 :
    QI.subset (cosEnc 121) (cosTable.getD 121 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix122 : tableOK cosTable cosEnc 122 = true :=
  tableOK_step cosTable cosEnc 121 cosPrefix121 cosEntry121

theorem cosEntry122 :
    QI.subset (cosEnc 122) (cosTable.getD 122 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix123 : tableOK cosTable cosEnc 123 = true :=
  tableOK_step cosTable cosEnc 122 cosPrefix122 cosEntry122

theorem cosEntry123 :
    QI.subset (cosEnc 123) (cosTable.getD 123 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix124 : tableOK cosTable cosEnc 124 = true :=
  tableOK_step cosTable cosEnc 123 cosPrefix123 cosEntry123

theorem cosEntry124 :
    QI.subset (cosEnc 124) (cosTable.getD 124 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix125 : tableOK cosTable cosEnc 125 = true :=
  tableOK_step cosTable cosEnc 124 cosPrefix124 cosEntry124

theorem cosEntry125 :
    QI.subset (cosEnc 125) (cosTable.getD 125 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix126 : tableOK cosTable cosEnc 126 = true :=
  tableOK_step cosTable cosEnc 125 cosPrefix125 cosEntry125

theorem cosEntry126 :
    QI.subset (cosEnc 126) (cosTable.getD 126 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix127 : tableOK cosTable cosEnc 127 = true :=
  tableOK_step cosTable cosEnc 126 cosPrefix126 cosEntry126

theorem cosEntry127 :
    QI.subset (cosEnc 127) (cosTable.getD 127 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix128 : tableOK cosTable cosEnc 128 = true :=
  tableOK_step cosTable cosEnc 127 cosPrefix127 cosEntry127


end Li2Lean.P0.CA.Pinned.Root084Moments

end
