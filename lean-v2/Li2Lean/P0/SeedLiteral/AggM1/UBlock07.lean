/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.ScalarCheck07
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge56
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge57
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge58
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge59
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge60
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge61
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge62
public import Li2Lean.P0.SeedLiteral.AggM1.Bridge63

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uBlock07 : (∏ i : Fin 8, uMat (embed111 i) (embed111 i)) = q07 := by
  rw [Fin.prod_univ_eight]
  change uMat 56 56 * uMat 57 57 * uMat 58 58 * uMat 59 59 * uMat 60 60 * uMat 61 61 * uMat 62 62 * uMat 63 63 = q07
  calc
    _ = d56 * d57 * d58 * d59 * d60 * d61 * d62 * d63 := (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) (congrArg₂ (fun x y : F => x * y) uDiag56 uDiag57) uDiag58) uDiag59) uDiag60) uDiag61) uDiag62) uDiag63)
    _ = q07 := uLiteralProduct07

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
