/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos000

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry008 :
    QI.subset (cosEnc 8) (cosTable.getD 8 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix009 : tableOK cosTable cosEnc 9 = true :=
  tableOK_step cosTable cosEnc 8 cosPrefix008 cosEntry008

theorem cosEntry009 :
    QI.subset (cosEnc 9) (cosTable.getD 9 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix010 : tableOK cosTable cosEnc 10 = true :=
  tableOK_step cosTable cosEnc 9 cosPrefix009 cosEntry009

theorem cosEntry010 :
    QI.subset (cosEnc 10) (cosTable.getD 10 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix011 : tableOK cosTable cosEnc 11 = true :=
  tableOK_step cosTable cosEnc 10 cosPrefix010 cosEntry010

theorem cosEntry011 :
    QI.subset (cosEnc 11) (cosTable.getD 11 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix012 : tableOK cosTable cosEnc 12 = true :=
  tableOK_step cosTable cosEnc 11 cosPrefix011 cosEntry011

theorem cosEntry012 :
    QI.subset (cosEnc 12) (cosTable.getD 12 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix013 : tableOK cosTable cosEnc 13 = true :=
  tableOK_step cosTable cosEnc 12 cosPrefix012 cosEntry012

theorem cosEntry013 :
    QI.subset (cosEnc 13) (cosTable.getD 13 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix014 : tableOK cosTable cosEnc 14 = true :=
  tableOK_step cosTable cosEnc 13 cosPrefix013 cosEntry013

theorem cosEntry014 :
    QI.subset (cosEnc 14) (cosTable.getD 14 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix015 : tableOK cosTable cosEnc 15 = true :=
  tableOK_step cosTable cosEnc 14 cosPrefix014 cosEntry014

theorem cosEntry015 :
    QI.subset (cosEnc 15) (cosTable.getD 15 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix016 : tableOK cosTable cosEnc 16 = true :=
  tableOK_step cosTable cosEnc 15 cosPrefix015 cosEntry015


end Li2Lean.P0.CA.Pinned.Root084Moments

end
