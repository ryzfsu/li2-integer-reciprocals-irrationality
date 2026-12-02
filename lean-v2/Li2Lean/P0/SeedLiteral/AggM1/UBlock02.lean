/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck02
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge16
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge17
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge18
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge19
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge20
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge21
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge22
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge23

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock02 : (∏ i : Fin 8, uMat (embed010 i) (embed010 i)) = q02 := by
  rw [Fin.prod_univ_eight]
  change uMat 16 16 * uMat 17 17 * uMat 18 18 * uMat 19 19 * uMat 20 20 * uMat 21 21 * uMat 22 22 * uMat 23 23 = q02
  calc
    _ = d16 * d17 * d18 * d19 * d20 * d21 * d22 * d23 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag16 uDiag17) uDiag18) uDiag19) uDiag20) uDiag21) uDiag22) uDiag23)
    _ = q02 := uLiteralProduct02

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
