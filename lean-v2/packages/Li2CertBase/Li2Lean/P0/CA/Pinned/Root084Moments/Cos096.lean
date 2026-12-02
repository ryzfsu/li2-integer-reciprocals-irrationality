/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos088

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry096 :
    QI.subset (cosEnc 96) (cosTable.getD 96 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix097 : tableOK cosTable cosEnc 97 = true :=
  tableOK_step cosTable cosEnc 96 cosPrefix096 cosEntry096

theorem cosEntry097 :
    QI.subset (cosEnc 97) (cosTable.getD 97 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix098 : tableOK cosTable cosEnc 98 = true :=
  tableOK_step cosTable cosEnc 97 cosPrefix097 cosEntry097

theorem cosEntry098 :
    QI.subset (cosEnc 98) (cosTable.getD 98 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix099 : tableOK cosTable cosEnc 99 = true :=
  tableOK_step cosTable cosEnc 98 cosPrefix098 cosEntry098

theorem cosEntry099 :
    QI.subset (cosEnc 99) (cosTable.getD 99 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix100 : tableOK cosTable cosEnc 100 = true :=
  tableOK_step cosTable cosEnc 99 cosPrefix099 cosEntry099

theorem cosEntry100 :
    QI.subset (cosEnc 100) (cosTable.getD 100 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix101 : tableOK cosTable cosEnc 101 = true :=
  tableOK_step cosTable cosEnc 100 cosPrefix100 cosEntry100

theorem cosEntry101 :
    QI.subset (cosEnc 101) (cosTable.getD 101 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix102 : tableOK cosTable cosEnc 102 = true :=
  tableOK_step cosTable cosEnc 101 cosPrefix101 cosEntry101

theorem cosEntry102 :
    QI.subset (cosEnc 102) (cosTable.getD 102 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix103 : tableOK cosTable cosEnc 103 = true :=
  tableOK_step cosTable cosEnc 102 cosPrefix102 cosEntry102

theorem cosEntry103 :
    QI.subset (cosEnc 103) (cosTable.getD 103 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix104 : tableOK cosTable cosEnc 104 = true :=
  tableOK_step cosTable cosEnc 103 cosPrefix103 cosEntry103


end Li2Lean.P0.CA.Pinned.Root084Moments

end
