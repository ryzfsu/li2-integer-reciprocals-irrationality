/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G034.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G034082X : Rat := ((2999328586988433650329 : Rat) / 1307732443485794605000)
def q11EdgeS003G034082Y : Rat := ((123035504405000000 : Rat) / 261546488697158921)
def q11EdgeS003G034082Xp : Rat := ((-137359201118700000 : Rat) / 261546488697158921)
def q11EdgeS003G034082Yp : Rat := ((54605854088350607091 : Rat) / 52309297739431784200)
theorem q11EdgeS003G034082X_exact : ellXq q11LiteralS003G034082C = q11EdgeS003G034082X := by
  have hBridge1 : q11LiteralS003G034082C = N3.frac (238453511302841079) (261546488697158921) := by simp only [q11LiteralS003G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2615464886971589210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (238453511302841079 : Int) * (2615464886971589210000 : Int) = (3048151234984217512857 : Int) * 10000 * 261546488697158921 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G034082C) = N3.frac (3048151234984217512857) (2615464886971589210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2615464886971589210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1307732443485794605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2615464886971589210000 + (3048151234984217512857 : Int) * 10000) * (1307732443485794605000 : Int) = (2999328586988433650329 : Int) * 10000 * 2615464886971589210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G034082C)) = N3.frac (2999328586988433650329) (1307732443485794605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G034082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G034082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G034082C = N3.frac (2999328586988433650329) (1307732443485794605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G034082X = N3.frac (2999328586988433650329) (1307732443485794605000) := by simp only [q11EdgeS003G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1307732443485794605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1307732443485794605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2999328586988433650329 : Int) * 1307732443485794605000 = (2999328586988433650329 : Int) * 1307732443485794605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G034082C = q11EdgeS003G034082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G034082Y_exact : ellYq q11LiteralS003G034082S = q11EdgeS003G034082Y := by
  have hBridge1 : q11LiteralS003G034082S = N3.frac (107454589000000000) (261546488697158921) := by simp only [q11LiteralS003G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (107454589000000000 : Int) * (261546488697158921 : Int) = (123035504405000000 : Int) * 200 * 261546488697158921 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G034082S) = N3.frac (123035504405000000) (261546488697158921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G034082S = (((229 : Rat) / 200) * q11LiteralS003G034082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G034082S = N3.frac (123035504405000000) (261546488697158921) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G034082Y = N3.frac (123035504405000000) (261546488697158921) := by simp only [q11EdgeS003G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (123035504405000000 : Int) * 261546488697158921 = (123035504405000000 : Int) * 261546488697158921 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G034082S = q11EdgeS003G034082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G034082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G034082S = q11EdgeS003G034082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G034082S = N3.frac (107454589000000000) (261546488697158921) := by simp only [q11LiteralS003G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (107454589000000000 : Int) * (261546488697158921 : Int) = (-137359201118700000 : Int) * 10000 * 261546488697158921 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G034082S) = N3.frac (-137359201118700000) (261546488697158921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G034082Xp = N3.frac (-137359201118700000) (261546488697158921) := by simp only [q11EdgeS003G034082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-137359201118700000 : Int) * 261546488697158921 = (-137359201118700000 : Int) * 261546488697158921 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G034082S) = q11EdgeS003G034082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G034082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G034082C = q11EdgeS003G034082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G034082C = N3.frac (238453511302841079) (261546488697158921) := by simp only [q11LiteralS003G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (261546488697158921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (52309297739431784200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (238453511302841079 : Int) * (52309297739431784200 : Int) = (54605854088350607091 : Int) * 200 * 261546488697158921 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G034082C) = N3.frac (54605854088350607091) (52309297739431784200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G034082Yp = N3.frac (54605854088350607091) (52309297739431784200) := by simp only [q11EdgeS003G034082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (52309297739431784200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (52309297739431784200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (54605854088350607091 : Int) * 52309297739431784200 = (54605854088350607091 : Int) * 52309297739431784200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G034082C) = q11EdgeS003G034082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
