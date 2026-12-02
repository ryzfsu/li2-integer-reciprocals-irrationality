/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck04
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge32
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge33
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge34
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge35
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge36
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge37
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge38
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge39

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock04 : (∏ i : Fin 8, uMat (embed100 i) (embed100 i)) = q04 := by
  rw [Fin.prod_univ_eight]
  change uMat 32 32 * uMat 33 33 * uMat 34 34 * uMat 35 35 * uMat 36 36 * uMat 37 37 * uMat 38 38 * uMat 39 39 = q04
  calc
    _ = d32 * d33 * d34 * d35 * d36 * d37 * d38 * d39 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag32 uDiag33) uDiag34) uDiag35) uDiag36) uDiag37) uDiag38) uDiag39)
    _ = q04 := uLiteralProduct04

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
