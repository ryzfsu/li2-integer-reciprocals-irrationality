/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos008

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry016 :
    QI.subset (cosEnc 16) (cosTable.getD 16 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix017 : tableOK cosTable cosEnc 17 = true :=
  tableOK_step cosTable cosEnc 16 cosPrefix016 cosEntry016

theorem cosEntry017 :
    QI.subset (cosEnc 17) (cosTable.getD 17 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix018 : tableOK cosTable cosEnc 18 = true :=
  tableOK_step cosTable cosEnc 17 cosPrefix017 cosEntry017

theorem cosEntry018 :
    QI.subset (cosEnc 18) (cosTable.getD 18 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix019 : tableOK cosTable cosEnc 19 = true :=
  tableOK_step cosTable cosEnc 18 cosPrefix018 cosEntry018

theorem cosEntry019 :
    QI.subset (cosEnc 19) (cosTable.getD 19 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix020 : tableOK cosTable cosEnc 20 = true :=
  tableOK_step cosTable cosEnc 19 cosPrefix019 cosEntry019

theorem cosEntry020 :
    QI.subset (cosEnc 20) (cosTable.getD 20 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix021 : tableOK cosTable cosEnc 21 = true :=
  tableOK_step cosTable cosEnc 20 cosPrefix020 cosEntry020

theorem cosEntry021 :
    QI.subset (cosEnc 21) (cosTable.getD 21 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix022 : tableOK cosTable cosEnc 22 = true :=
  tableOK_step cosTable cosEnc 21 cosPrefix021 cosEntry021

theorem cosEntry022 :
    QI.subset (cosEnc 22) (cosTable.getD 22 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix023 : tableOK cosTable cosEnc 23 = true :=
  tableOK_step cosTable cosEnc 22 cosPrefix022 cosEntry022

theorem cosEntry023 :
    QI.subset (cosEnc 23) (cosTable.getD 23 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix024 : tableOK cosTable cosEnc 24 = true :=
  tableOK_step cosTable cosEnc 23 cosPrefix023 cosEntry023


end Li2Lean.P0.CA.Pinned.Root084Moments

end
