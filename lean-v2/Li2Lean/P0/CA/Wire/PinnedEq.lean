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
public import Li2Lean.P0.CA.Receipt.Data
public import Li2Lean.P0.ConfigData
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Core
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half00
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half01
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half02
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half03
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half04
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half05
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half06
public import Li2Lean.P0.CA.Wire.PinnedEqM1.Half07

@[expose] public section


/-!
# Data identity: receipt pinned rows = `ConfigData.pinnedCells`

`Receipt.Data.pinnedRows` (CA-R, from `pinned_cells.csv`, SHA-256 `5d47648d…`)
and `ConfigData.pinnedCells` (the list for which CA-P proved every row) are the
same list of rational cells. Checked by the kernel.
-/

set_option maxRecDepth 100000

namespace Li2Lean.P0.CA.Wire

private theorem pinnedRowsShard00_eq :
    Receipt.Data.pinnedRows00 =
    ConfigData.pinnedCellsChunk000 ++
    ConfigData.pinnedCellsChunk001 ++
    ConfigData.pinnedCellsChunk002 ++
    ConfigData.pinnedCellsChunk003 ++
    ConfigData.pinnedCellsChunk004 ++
    ConfigData.pinnedCellsChunk005 ++
    ConfigData.pinnedCellsChunk006 ++
    ConfigData.pinnedCellsChunk007 :=
  PinnedEqM1.join_halves Receipt.Data.pinnedRows00
    ConfigData.pinnedCellsChunk000 ConfigData.pinnedCellsChunk001 ConfigData.pinnedCellsChunk002 ConfigData.pinnedCellsChunk003 ConfigData.pinnedCellsChunk004 ConfigData.pinnedCellsChunk005 ConfigData.pinnedCellsChunk006 ConfigData.pinnedCellsChunk007
    PinnedEqM1.half00_eq PinnedEqM1.half01_eq

private theorem pinnedRowsShard01_eq :
    Receipt.Data.pinnedRows01 =
    ConfigData.pinnedCellsChunk008 ++
    ConfigData.pinnedCellsChunk009 ++
    ConfigData.pinnedCellsChunk010 ++
    ConfigData.pinnedCellsChunk011 ++
    ConfigData.pinnedCellsChunk012 ++
    ConfigData.pinnedCellsChunk013 ++
    ConfigData.pinnedCellsChunk014 ++
    ConfigData.pinnedCellsChunk015 :=
  PinnedEqM1.join_halves Receipt.Data.pinnedRows01
    ConfigData.pinnedCellsChunk008 ConfigData.pinnedCellsChunk009 ConfigData.pinnedCellsChunk010 ConfigData.pinnedCellsChunk011 ConfigData.pinnedCellsChunk012 ConfigData.pinnedCellsChunk013 ConfigData.pinnedCellsChunk014 ConfigData.pinnedCellsChunk015
    PinnedEqM1.half02_eq PinnedEqM1.half03_eq

private theorem pinnedRowsShard02_eq :
    Receipt.Data.pinnedRows02 =
    ConfigData.pinnedCellsChunk016 ++
    ConfigData.pinnedCellsChunk017 ++
    ConfigData.pinnedCellsChunk018 ++
    ConfigData.pinnedCellsChunk019 ++
    ConfigData.pinnedCellsChunk020 ++
    ConfigData.pinnedCellsChunk021 ++
    ConfigData.pinnedCellsChunk022 ++
    ConfigData.pinnedCellsChunk023 :=
  PinnedEqM1.join_halves Receipt.Data.pinnedRows02
    ConfigData.pinnedCellsChunk016 ConfigData.pinnedCellsChunk017 ConfigData.pinnedCellsChunk018 ConfigData.pinnedCellsChunk019 ConfigData.pinnedCellsChunk020 ConfigData.pinnedCellsChunk021 ConfigData.pinnedCellsChunk022 ConfigData.pinnedCellsChunk023
    PinnedEqM1.half04_eq PinnedEqM1.half05_eq

private theorem pinnedRowsShard03_eq :
    Receipt.Data.pinnedRows03 =
    ConfigData.pinnedCellsChunk024 ++
    ConfigData.pinnedCellsChunk025 ++
    ConfigData.pinnedCellsChunk026 ++
    ConfigData.pinnedCellsChunk027 ++
    ConfigData.pinnedCellsChunk028 ++
    ConfigData.pinnedCellsChunk029 ++
    ConfigData.pinnedCellsChunk030 ++
    ConfigData.pinnedCellsChunk031 :=
  PinnedEqM1.join_halves Receipt.Data.pinnedRows03
    ConfigData.pinnedCellsChunk024 ConfigData.pinnedCellsChunk025 ConfigData.pinnedCellsChunk026 ConfigData.pinnedCellsChunk027 ConfigData.pinnedCellsChunk028 ConfigData.pinnedCellsChunk029 ConfigData.pinnedCellsChunk030 ConfigData.pinnedCellsChunk031
    PinnedEqM1.half06_eq PinnedEqM1.half07_eq

theorem pinnedRows_eq : Receipt.Data.pinnedRows = ConfigData.pinnedCells := by
  exact (PinnedEqM1.congr_four
    pinnedRowsShard00_eq pinnedRowsShard01_eq pinnedRowsShard02_eq pinnedRowsShard03_eq).trans
    (PinnedEqM1.flatten_four_eights
      ConfigData.pinnedCellsChunk000
      ConfigData.pinnedCellsChunk001
      ConfigData.pinnedCellsChunk002
      ConfigData.pinnedCellsChunk003
      ConfigData.pinnedCellsChunk004
      ConfigData.pinnedCellsChunk005
      ConfigData.pinnedCellsChunk006
      ConfigData.pinnedCellsChunk007
      ConfigData.pinnedCellsChunk008
      ConfigData.pinnedCellsChunk009
      ConfigData.pinnedCellsChunk010
      ConfigData.pinnedCellsChunk011
      ConfigData.pinnedCellsChunk012
      ConfigData.pinnedCellsChunk013
      ConfigData.pinnedCellsChunk014
      ConfigData.pinnedCellsChunk015
      ConfigData.pinnedCellsChunk016
      ConfigData.pinnedCellsChunk017
      ConfigData.pinnedCellsChunk018
      ConfigData.pinnedCellsChunk019
      ConfigData.pinnedCellsChunk020
      ConfigData.pinnedCellsChunk021
      ConfigData.pinnedCellsChunk022
      ConfigData.pinnedCellsChunk023
      ConfigData.pinnedCellsChunk024
      ConfigData.pinnedCellsChunk025
      ConfigData.pinnedCellsChunk026
      ConfigData.pinnedCellsChunk027
      ConfigData.pinnedCellsChunk028
      ConfigData.pinnedCellsChunk029
      ConfigData.pinnedCellsChunk030
      ConfigData.pinnedCellsChunk031)

end Li2Lean.P0.CA.Wire

end
