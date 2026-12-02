/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.CA.Pinned.Checker

@[expose] public section
namespace Li2Lean.P0.CA.Pinned.Root082Successor.CheckpointDecidable
open Li2Lean.P0.CA.Pinned
deriving instance DecidableEq for Model
deriving instance DecidableEq for Split
end Li2Lean.P0.CA.Pinned.Root082Successor.CheckpointDecidable
end
