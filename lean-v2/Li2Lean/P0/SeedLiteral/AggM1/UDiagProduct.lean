/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
public import Li2Lean.P0.SeedLiteral.AggM1.ProductShape
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock00
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock01
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock02
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock03
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock04
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock05
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock06
public import Li2Lean.P0.SeedLiteral.AggM1.UBlock07

@[expose] public section
namespace Li2Lean.P0.SeedLiteral.Root089SeedAggM1
set_option maxRecDepth 1000000

theorem uScalarProduct : (((q00 * q01) * (q02 * q03)) * ((q04 * q05) * (q06 * q07))) = (30 : F) := by
  have h0 : q00 = s01 := by
    calc
      q00 = s00 * q00 := by rw [s00, one_mul]
      _ = s01 := uStep00
  have h1 : q00 * q01 = s02 := by
    calc
      _ = s01 * q01 := congrArg (fun x : F => x * q01) h0
      _ = s02 := uStep01
  have h2 : q00 * q01 * q02 = s03 := by
    calc
      _ = s02 * q02 := congrArg (fun x : F => x * q02) h1
      _ = s03 := uStep02
  have h3 : q00 * q01 * q02 * q03 = s04 := by
    calc
      _ = s03 * q03 := congrArg (fun x : F => x * q03) h2
      _ = s04 := uStep03
  have h4 : q00 * q01 * q02 * q03 * q04 = s05 := by
    calc
      _ = s04 * q04 := congrArg (fun x : F => x * q04) h3
      _ = s05 := uStep04
  have h5 : q00 * q01 * q02 * q03 * q04 * q05 = s06 := by
    calc
      _ = s05 * q05 := congrArg (fun x : F => x * q05) h4
      _ = s06 := uStep05
  have h6 : q00 * q01 * q02 * q03 * q04 * q05 * q06 = s07 := by
    calc
      _ = s06 * q06 := congrArg (fun x : F => x * q06) h5
      _ = s07 := uStep06
  have h7 : q00 * q01 * q02 * q03 * q04 * q05 * q06 * q07 = s08 := by
    calc
      _ = s07 * q07 := congrArg (fun x : F => x * q07) h6
      _ = s08 := uStep07
  simpa only [mul_assoc, s08] using h7

theorem uDiagProduct : (∏ i : Fin 64, uMat i i) = 30 := by
  rw [split64]
  rw [uBlock00, uBlock01, uBlock02, uBlock03, uBlock04, uBlock05, uBlock06, uBlock07]
  exact uScalarProduct

end Li2Lean.P0.SeedLiteral.Root089SeedAggM1
end
