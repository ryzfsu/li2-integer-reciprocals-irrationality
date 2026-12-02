/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Receipt.Data.Pinned02
public import Li2Lean.P0.ConfigDataPinned

@[expose] public section
namespace Li2Lean.P0.CA.Wire.PinnedEqM1
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Original-data equality for one 1024-row half; no data owner changes. -/
theorem half05_eq :
    (Li2Lean.P0.CA.Receipt.Data.pinnedRows02).drop 1024 =
    Li2Lean.P0.ConfigData.pinnedCellsChunk020 ++
    Li2Lean.P0.ConfigData.pinnedCellsChunk021 ++
    Li2Lean.P0.ConfigData.pinnedCellsChunk022 ++
    Li2Lean.P0.ConfigData.pinnedCellsChunk023 := by
  decide +kernel

end Li2Lean.P0.CA.Wire.PinnedEqM1
end
