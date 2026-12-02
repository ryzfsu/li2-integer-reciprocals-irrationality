/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.BridgeCore

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosPrefix000 : tableOK cosTable cosEnc 0 = true :=
  tableOK_zero cosTable cosEnc

theorem cosEntry000 :
    QI.subset (cosEnc 0) (cosTable.getD 0 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix001 : tableOK cosTable cosEnc 1 = true :=
  tableOK_step cosTable cosEnc 0 cosPrefix000 cosEntry000

theorem cosEntry001 :
    QI.subset (cosEnc 1) (cosTable.getD 1 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix002 : tableOK cosTable cosEnc 2 = true :=
  tableOK_step cosTable cosEnc 1 cosPrefix001 cosEntry001

theorem cosEntry002 :
    QI.subset (cosEnc 2) (cosTable.getD 2 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix003 : tableOK cosTable cosEnc 3 = true :=
  tableOK_step cosTable cosEnc 2 cosPrefix002 cosEntry002

theorem cosEntry003 :
    QI.subset (cosEnc 3) (cosTable.getD 3 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix004 : tableOK cosTable cosEnc 4 = true :=
  tableOK_step cosTable cosEnc 3 cosPrefix003 cosEntry003

theorem cosEntry004 :
    QI.subset (cosEnc 4) (cosTable.getD 4 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix005 : tableOK cosTable cosEnc 5 = true :=
  tableOK_step cosTable cosEnc 4 cosPrefix004 cosEntry004

theorem cosEntry005 :
    QI.subset (cosEnc 5) (cosTable.getD 5 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix006 : tableOK cosTable cosEnc 6 = true :=
  tableOK_step cosTable cosEnc 5 cosPrefix005 cosEntry005

theorem cosEntry006 :
    QI.subset (cosEnc 6) (cosTable.getD 6 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix007 : tableOK cosTable cosEnc 7 = true :=
  tableOK_step cosTable cosEnc 6 cosPrefix006 cosEntry006

theorem cosEntry007 :
    QI.subset (cosEnc 7) (cosTable.getD 7 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix008 : tableOK cosTable cosEnc 8 = true :=
  tableOK_step cosTable cosEnc 7 cosPrefix007 cosEntry007


end Li2Lean.P0.CA.Pinned.Root084Moments

end
