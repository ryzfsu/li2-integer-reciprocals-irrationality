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
public import Li2Lean.P0.RateLowSplit093.Numeric

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 8192

namespace Li2Lean.P0.Integerization

theorem batch000_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 0).take 32 = batch000 := by
  rfl

theorem batch001_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 32).take 32 = batch001 := by
  rfl

theorem batch002_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 64).take 32 = batch002 := by
  rfl

theorem batch003_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 96).take 32 = batch003 := by
  rfl

theorem batch004_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 128).take 32 = batch004 := by
  rfl

theorem batch005_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 160).take 32 = batch005 := by
  rfl

theorem batch006_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 192).take 32 = batch006 := by
  rfl

theorem batch007_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 224).take 32 = batch007 := by
  rfl

theorem batch008_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 256).take 32 = batch008 := by
  rfl

theorem batch009_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 288).take 32 = batch009 := by
  rfl

theorem batch010_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 320).take 32 = batch010 := by
  rfl

theorem batch011_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 352).take 32 = batch011 := by
  rfl

theorem batch012_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 384).take 32 = batch012 := by
  rfl

theorem batch013_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 416).take 32 = batch013 := by
  rfl

theorem batch014_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 448).take 32 = batch014 := by
  rfl

theorem batch015_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 480).take 32 = batch015 := by
  rfl

theorem batch016_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 512).take 32 = batch016 := by
  rfl

theorem batch017_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 544).take 32 = batch017 := by
  rfl

theorem batch018_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 576).take 32 = batch018 := by
  rfl

theorem batch019_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 608).take 32 = batch019 := by
  rfl

theorem batch020_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 640).take 32 = batch020 := by
  rfl

theorem batch021_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 672).take 32 = batch021 := by
  rfl

theorem batch022_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 704).take 32 = batch022 := by
  rfl

theorem batch023_slice :
    ((Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData).drop 736).take 20 = batch023 := by
  rfl

theorem p0LowData_length093 : p0LowCellData.length = Li2Lean.IntegerizationTables.lowPieces.length := by
  rfl

theorem p0LowData_zip093 : Li2Lean.IntegerizationTables.lowPieces.zip p0LowCellData =
    batch000 ++ batch001 ++ batch002 ++ batch003 ++ batch004 ++ batch005 ++ batch006 ++ batch007 ++ batch008 ++ batch009 ++ batch010 ++ batch011 ++ batch012 ++ batch013 ++ batch014 ++ batch015 ++ batch016 ++ batch017 ++ batch018 ++ batch019 ++ batch020 ++ batch021 ++ batch022 ++ batch023 := by
  rfl

end Li2Lean.P0.Integerization

end
