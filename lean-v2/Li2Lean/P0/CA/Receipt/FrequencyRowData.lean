/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency00
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency01
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency02
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency03
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency04
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency05
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency06
public import Li2Lean.P0.CA.Receipt.FrozenData.Frequency07

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Li2Lean.P0.CA.Receipt.Data
open Li2Lean.F_L8

def frequencyRows : List ReceiptCell :=
  frequencyRows00 ++ frequencyRows01 ++ frequencyRows02 ++ frequencyRows03 ++ frequencyRows04 ++ frequencyRows05 ++ frequencyRows06 ++ frequencyRows07

end Li2Lean.P0.CA.Receipt.Data
end
