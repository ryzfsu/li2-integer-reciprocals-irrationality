/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck03
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge24
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge25
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge26
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge27
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge28
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge29
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge30
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge31

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock03 : (∏ i : Fin 8, uMat (embed011 i) (embed011 i)) = q03 := by
  rw [Fin.prod_univ_eight]
  change uMat 24 24 * uMat 25 25 * uMat 26 26 * uMat 27 27 * uMat 28 28 * uMat 29 29 * uMat 30 30 * uMat 31 31 = q03
  calc
    _ = d24 * d25 * d26 * d27 * d28 * d29 * d30 * d31 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag24 uDiag25) uDiag26) uDiag27) uDiag28) uDiag29) uDiag30) uDiag31)
    _ = q03 := uLiteralProduct03

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
