/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos056

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry064 :
    QI.subset (cosEnc 64) (cosTable.getD 64 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix065 : tableOK cosTable cosEnc 65 = true :=
  tableOK_step cosTable cosEnc 64 cosPrefix064 cosEntry064

theorem cosEntry065 :
    QI.subset (cosEnc 65) (cosTable.getD 65 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix066 : tableOK cosTable cosEnc 66 = true :=
  tableOK_step cosTable cosEnc 65 cosPrefix065 cosEntry065

theorem cosEntry066 :
    QI.subset (cosEnc 66) (cosTable.getD 66 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix067 : tableOK cosTable cosEnc 67 = true :=
  tableOK_step cosTable cosEnc 66 cosPrefix066 cosEntry066

theorem cosEntry067 :
    QI.subset (cosEnc 67) (cosTable.getD 67 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix068 : tableOK cosTable cosEnc 68 = true :=
  tableOK_step cosTable cosEnc 67 cosPrefix067 cosEntry067

theorem cosEntry068 :
    QI.subset (cosEnc 68) (cosTable.getD 68 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix069 : tableOK cosTable cosEnc 69 = true :=
  tableOK_step cosTable cosEnc 68 cosPrefix068 cosEntry068

theorem cosEntry069 :
    QI.subset (cosEnc 69) (cosTable.getD 69 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix070 : tableOK cosTable cosEnc 70 = true :=
  tableOK_step cosTable cosEnc 69 cosPrefix069 cosEntry069

theorem cosEntry070 :
    QI.subset (cosEnc 70) (cosTable.getD 70 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix071 : tableOK cosTable cosEnc 71 = true :=
  tableOK_step cosTable cosEnc 70 cosPrefix070 cosEntry070

theorem cosEntry071 :
    QI.subset (cosEnc 71) (cosTable.getD 71 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix072 : tableOK cosTable cosEnc 72 = true :=
  tableOK_step cosTable cosEnc 71 cosPrefix071 cosEntry071


end Li2Lean.P0.CA.Pinned.Root084Moments

end
