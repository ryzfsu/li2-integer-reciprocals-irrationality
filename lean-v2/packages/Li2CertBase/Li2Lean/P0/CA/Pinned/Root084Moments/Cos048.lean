/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos040

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry048 :
    QI.subset (cosEnc 48) (cosTable.getD 48 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix049 : tableOK cosTable cosEnc 49 = true :=
  tableOK_step cosTable cosEnc 48 cosPrefix048 cosEntry048

theorem cosEntry049 :
    QI.subset (cosEnc 49) (cosTable.getD 49 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix050 : tableOK cosTable cosEnc 50 = true :=
  tableOK_step cosTable cosEnc 49 cosPrefix049 cosEntry049

theorem cosEntry050 :
    QI.subset (cosEnc 50) (cosTable.getD 50 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix051 : tableOK cosTable cosEnc 51 = true :=
  tableOK_step cosTable cosEnc 50 cosPrefix050 cosEntry050

theorem cosEntry051 :
    QI.subset (cosEnc 51) (cosTable.getD 51 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix052 : tableOK cosTable cosEnc 52 = true :=
  tableOK_step cosTable cosEnc 51 cosPrefix051 cosEntry051

theorem cosEntry052 :
    QI.subset (cosEnc 52) (cosTable.getD 52 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix053 : tableOK cosTable cosEnc 53 = true :=
  tableOK_step cosTable cosEnc 52 cosPrefix052 cosEntry052

theorem cosEntry053 :
    QI.subset (cosEnc 53) (cosTable.getD 53 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix054 : tableOK cosTable cosEnc 54 = true :=
  tableOK_step cosTable cosEnc 53 cosPrefix053 cosEntry053

theorem cosEntry054 :
    QI.subset (cosEnc 54) (cosTable.getD 54 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix055 : tableOK cosTable cosEnc 55 = true :=
  tableOK_step cosTable cosEnc 54 cosPrefix054 cosEntry054

theorem cosEntry055 :
    QI.subset (cosEnc 55) (cosTable.getD 55 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix056 : tableOK cosTable cosEnc 56 = true :=
  tableOK_step cosTable cosEnc 55 cosPrefix055 cosEntry055


end Li2Lean.P0.CA.Pinned.Root084Moments

end
