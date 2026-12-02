/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck01
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge08
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge09
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge10
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge11
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge12
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge13
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge14
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge15

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock01 : (∏ i : Fin 8, uMat (embed001 i) (embed001 i)) = q01 := by
  rw [Fin.prod_univ_eight]
  change uMat 8 8 * uMat 9 9 * uMat 10 10 * uMat 11 11 * uMat 12 12 * uMat 13 13 * uMat 14 14 * uMat 15 15 = q01
  calc
    _ = d08 * d09 * d10 * d11 * d12 * d13 * d14 * d15 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag08 uDiag09) uDiag10) uDiag11) uDiag12) uDiag13) uDiag14) uDiag15)
    _ = q01 := uLiteralProduct01

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
