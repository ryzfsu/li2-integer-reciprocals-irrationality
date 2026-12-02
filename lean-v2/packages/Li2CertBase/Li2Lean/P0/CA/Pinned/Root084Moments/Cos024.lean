/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos016

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry024 :
    QI.subset (cosEnc 24) (cosTable.getD 24 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix025 : tableOK cosTable cosEnc 25 = true :=
  tableOK_step cosTable cosEnc 24 cosPrefix024 cosEntry024

theorem cosEntry025 :
    QI.subset (cosEnc 25) (cosTable.getD 25 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix026 : tableOK cosTable cosEnc 26 = true :=
  tableOK_step cosTable cosEnc 25 cosPrefix025 cosEntry025

theorem cosEntry026 :
    QI.subset (cosEnc 26) (cosTable.getD 26 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix027 : tableOK cosTable cosEnc 27 = true :=
  tableOK_step cosTable cosEnc 26 cosPrefix026 cosEntry026

theorem cosEntry027 :
    QI.subset (cosEnc 27) (cosTable.getD 27 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix028 : tableOK cosTable cosEnc 28 = true :=
  tableOK_step cosTable cosEnc 27 cosPrefix027 cosEntry027

theorem cosEntry028 :
    QI.subset (cosEnc 28) (cosTable.getD 28 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix029 : tableOK cosTable cosEnc 29 = true :=
  tableOK_step cosTable cosEnc 28 cosPrefix028 cosEntry028

theorem cosEntry029 :
    QI.subset (cosEnc 29) (cosTable.getD 29 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix030 : tableOK cosTable cosEnc 30 = true :=
  tableOK_step cosTable cosEnc 29 cosPrefix029 cosEntry029

theorem cosEntry030 :
    QI.subset (cosEnc 30) (cosTable.getD 30 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix031 : tableOK cosTable cosEnc 31 = true :=
  tableOK_step cosTable cosEnc 30 cosPrefix030 cosEntry030

theorem cosEntry031 :
    QI.subset (cosEnc 31) (cosTable.getD 31 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix032 : tableOK cosTable cosEnc 32 = true :=
  tableOK_step cosTable cosEnc 31 cosPrefix031 cosEntry031


end Li2Lean.P0.CA.Pinned.Root084Moments

end
