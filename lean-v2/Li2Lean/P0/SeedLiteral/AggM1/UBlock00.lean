/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck00
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge00
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge01
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge02
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge03
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge04
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge05
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge06
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge07

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock00 : (∏ i : Fin 8, uMat (embed000 i) (embed000 i)) = q00 := by
  rw [Fin.prod_univ_eight]
  change uMat 0 0 * uMat 1 1 * uMat 2 2 * uMat 3 3 * uMat 4 4 * uMat 5 5 * uMat 6 6 * uMat 7 7 = q00
  calc
    _ = d00 * d01 * d02 * d03 * d04 * d05 * d06 * d07 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag00 uDiag01) uDiag02) uDiag03) uDiag04) uDiag05) uDiag06) uDiag07)
    _ = q00 := uLiteralProduct00

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
