/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
public import Li2Lean.P0.CA.Receipt.FrequencyRowData
public import Li2Lean.P0.CA.Frequency.RowData
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard00
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard01
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard02
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard03
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard04
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard05
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard06
public import Li2Lean.P0.CA.Wire.FrequencyIdentity2048.Shard07

@[expose] public section


/-!
# Data identity: receipt frequency rows = CA-F frequency rows

`Receipt.Data.frequencyRows` (CA-R) and `CA.Frequency.frequencyRows` (CA-F),
both generated from `frequency_cells.csv` (SHA-256 `d6295c9c…`), are the same
list of rational cells. Checked by the kernel.
-/

set_option maxRecDepth 100000

namespace Li2Lean.P0.CA.Wire

theorem frequencyRows_eq : Receipt.Data.frequencyRows = CA.Frequency.frequencyRows := by
  unfold Receipt.Data.frequencyRows CA.Frequency.frequencyRows
  rw [Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard00_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard01_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard02_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard03_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard04_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard05_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard06_eq, Li2Lean.P0.CA.Wire.FrequencyIdentity2048.shard07_eq]
  simp only [List.append_assoc]

end Li2Lean.P0.CA.Wire

end
