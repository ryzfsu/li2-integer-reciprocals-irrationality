/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Root084Moments.Cos048

@[expose] public section

set_option Elab.async false

namespace Li2Lean.P0.CA.Pinned.Root084Moments

open Li2Lean.P0.CA.Pinned

theorem cosEntry056 :
    QI.subset (cosEnc 56) (cosTable.getD 56 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix057 : tableOK cosTable cosEnc 57 = true :=
  tableOK_step cosTable cosEnc 56 cosPrefix056 cosEntry056

theorem cosEntry057 :
    QI.subset (cosEnc 57) (cosTable.getD 57 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix058 : tableOK cosTable cosEnc 58 = true :=
  tableOK_step cosTable cosEnc 57 cosPrefix057 cosEntry057

theorem cosEntry058 :
    QI.subset (cosEnc 58) (cosTable.getD 58 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix059 : tableOK cosTable cosEnc 59 = true :=
  tableOK_step cosTable cosEnc 58 cosPrefix058 cosEntry058

theorem cosEntry059 :
    QI.subset (cosEnc 59) (cosTable.getD 59 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix060 : tableOK cosTable cosEnc 60 = true :=
  tableOK_step cosTable cosEnc 59 cosPrefix059 cosEntry059

theorem cosEntry060 :
    QI.subset (cosEnc 60) (cosTable.getD 60 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix061 : tableOK cosTable cosEnc 61 = true :=
  tableOK_step cosTable cosEnc 60 cosPrefix060 cosEntry060

theorem cosEntry061 :
    QI.subset (cosEnc 61) (cosTable.getD 61 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix062 : tableOK cosTable cosEnc 62 = true :=
  tableOK_step cosTable cosEnc 61 cosPrefix061 cosEntry061

theorem cosEntry062 :
    QI.subset (cosEnc 62) (cosTable.getD 62 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix063 : tableOK cosTable cosEnc 63 = true :=
  tableOK_step cosTable cosEnc 62 cosPrefix062 cosEntry062

theorem cosEntry063 :
    QI.subset (cosEnc 63) (cosTable.getD 63 ⟨0, 0⟩) = true := by
  decide +kernel

theorem cosPrefix064 : tableOK cosTable cosEnc 64 = true :=
  tableOK_step cosTable cosEnc 63 cosPrefix063 cosEntry063


end Li2Lean.P0.CA.Pinned.Root084Moments

end
