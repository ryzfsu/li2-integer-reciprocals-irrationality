/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.PackedLU

@[expose] public section
namespace Li2Lean.P0.SeedLiteral

theorem p0_seed_lu : aMat = lMat * uMat := by
  funext i j
  exact PackedLU.sound PackedLU.checkAll_eq_true i j

end Li2Lean.P0.SeedLiteral
end
