/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck06
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge48
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge49
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge50
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge51
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge52
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge53
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge54
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge55

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock06 : (∏ i : Fin 8, uMat (embed110 i) (embed110 i)) = q06 := by
  rw [Fin.prod_univ_eight]
  change uMat 48 48 * uMat 49 49 * uMat 50 50 * uMat 51 51 * uMat 52 52 * uMat 53 53 * uMat 54 54 * uMat 55 55 = q06
  calc
    _ = d48 * d49 * d50 * d51 * d52 * d53 * d54 * d55 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag48 uDiag49) uDiag50) uDiag51) uDiag52) uDiag53) uDiag54) uDiag55)
    _ = q06 := uLiteralProduct06

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
