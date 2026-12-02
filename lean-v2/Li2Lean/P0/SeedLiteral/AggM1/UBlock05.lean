/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck05
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge40
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge41
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge42
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge43
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge44
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge45
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge46
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge47

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock05 : (∏ i : Fin 8, uMat (embed101 i) (embed101 i)) = q05 := by
  rw [Fin.prod_univ_eight]
  change uMat 40 40 * uMat 41 41 * uMat 42 42 * uMat 43 43 * uMat 44 44 * uMat 45 45 * uMat 46 46 * uMat 47 47 = q05
  calc
    _ = d40 * d41 * d42 * d43 * d44 * d45 * d46 * d47 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag40 uDiag41) uDiag42) uDiag43) uDiag44) uDiag45) uDiag46) uDiag47)
    _ = q05 := uLiteralProduct05

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
