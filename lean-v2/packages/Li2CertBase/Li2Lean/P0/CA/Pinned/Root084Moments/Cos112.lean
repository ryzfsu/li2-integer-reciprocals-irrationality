/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos104

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry112 :
    QI.subset (cosEnc 112) (cosTable.getD 112 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix113 : tableOK cosTable cosEnc 113 = true :=
  tableOK_step cosTable cosEnc 112 cosPrefix112 cosEntry112

theorem cosEntry113 :
    QI.subset (cosEnc 113) (cosTable.getD 113 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix114 : tableOK cosTable cosEnc 114 = true :=
  tableOK_step cosTable cosEnc 113 cosPrefix113 cosEntry113

theorem cosEntry114 :
    QI.subset (cosEnc 114) (cosTable.getD 114 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix115 : tableOK cosTable cosEnc 115 = true :=
  tableOK_step cosTable cosEnc 114 cosPrefix114 cosEntry114

theorem cosEntry115 :
    QI.subset (cosEnc 115) (cosTable.getD 115 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix116 : tableOK cosTable cosEnc 116 = true :=
  tableOK_step cosTable cosEnc 115 cosPrefix115 cosEntry115

theorem cosEntry116 :
    QI.subset (cosEnc 116) (cosTable.getD 116 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix117 : tableOK cosTable cosEnc 117 = true :=
  tableOK_step cosTable cosEnc 116 cosPrefix116 cosEntry116

theorem cosEntry117 :
    QI.subset (cosEnc 117) (cosTable.getD 117 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix118 : tableOK cosTable cosEnc 118 = true :=
  tableOK_step cosTable cosEnc 117 cosPrefix117 cosEntry117

theorem cosEntry118 :
    QI.subset (cosEnc 118) (cosTable.getD 118 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix119 : tableOK cosTable cosEnc 119 = true :=
  tableOK_step cosTable cosEnc 118 cosPrefix118 cosEntry118

theorem cosEntry119 :
    QI.subset (cosEnc 119) (cosTable.getD 119 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix120 : tableOK cosTable cosEnc 120 = true :=
  tableOK_step cosTable cosEnc 119 cosPrefix119 cosEntry119


end Li2Lean.P0.CA.Pinned.Root084Moments

end
