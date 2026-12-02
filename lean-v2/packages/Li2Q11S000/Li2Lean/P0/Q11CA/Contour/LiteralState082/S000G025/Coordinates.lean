/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G025.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G025082X : Rat := ((12031712650201017808249 : Rat) / 5001913114507205005000)
def q11EdgeS000G025082Y : Rat := ((44794115210000000 : Rat) / 1000382622901441001)
def q11EdgeS000G025082Xp : Rat := ((-50009010893400000 : Rat) / 1000382622901441001)
def q11EdgeS000G025082Yp : Rat := ((228912379355570010771 : Rat) / 200076524580288200200)
theorem q11EdgeS000G025082X_exact : ellXq q11LiteralS000G025082C = q11EdgeS000G025082X := by
  have hBridge1 : q11LiteralS000G025082C = N3.frac (999617377098558999) (1000382622901441001) := by simp only [q11LiteralS000G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10003826229014410010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (999617377098558999 : Int) * (10003826229014410010000 : Int) = (12778108931450879684217 : Int) * 10000 * 1000382622901441001 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G025082C) = N3.frac (12778108931450879684217) (10003826229014410010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10003826229014410010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5001913114507205005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10003826229014410010000 + (12778108931450879684217 : Int) * 10000) * (5001913114507205005000 : Int) = (12031712650201017808249 : Int) * 10000 * 10003826229014410010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G025082C)) = N3.frac (12031712650201017808249) (5001913114507205005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G025082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G025082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G025082C = N3.frac (12031712650201017808249) (5001913114507205005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G025082X = N3.frac (12031712650201017808249) (5001913114507205005000) := by simp only [q11EdgeS000G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5001913114507205005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5001913114507205005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12031712650201017808249 : Int) * 5001913114507205005000 = (12031712650201017808249 : Int) * 5001913114507205005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G025082C = q11EdgeS000G025082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G025082Y_exact : ellYq q11LiteralS000G025082S = q11EdgeS000G025082Y := by
  have hBridge1 : q11LiteralS000G025082S = N3.frac (39121498000000000) (1000382622901441001) := by simp only [q11LiteralS000G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39121498000000000 : Int) * (1000382622901441001 : Int) = (44794115210000000 : Int) * 200 * 1000382622901441001 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G025082S) = N3.frac (44794115210000000) (1000382622901441001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G025082S = (((229 : Rat) / 200) * q11LiteralS000G025082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G025082S = N3.frac (44794115210000000) (1000382622901441001) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G025082Y = N3.frac (44794115210000000) (1000382622901441001) := by simp only [q11EdgeS000G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44794115210000000 : Int) * 1000382622901441001 = (44794115210000000 : Int) * 1000382622901441001 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G025082S = q11EdgeS000G025082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G025082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G025082S = q11EdgeS000G025082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G025082S = N3.frac (39121498000000000) (1000382622901441001) := by simp only [q11LiteralS000G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (39121498000000000 : Int) * (1000382622901441001 : Int) = (-50009010893400000 : Int) * 10000 * 1000382622901441001 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G025082S) = N3.frac (-50009010893400000) (1000382622901441001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G025082Xp = N3.frac (-50009010893400000) (1000382622901441001) := by simp only [q11EdgeS000G025082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-50009010893400000 : Int) * 1000382622901441001 = (-50009010893400000 : Int) * 1000382622901441001 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G025082S) = q11EdgeS000G025082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G025082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G025082C = q11EdgeS000G025082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G025082C = N3.frac (999617377098558999) (1000382622901441001) := by simp only [q11LiteralS000G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000382622901441001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200076524580288200200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (999617377098558999 : Int) * (200076524580288200200 : Int) = (228912379355570010771 : Int) * 200 * 1000382622901441001 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G025082C) = N3.frac (228912379355570010771) (200076524580288200200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G025082Yp = N3.frac (228912379355570010771) (200076524580288200200) := by simp only [q11EdgeS000G025082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200076524580288200200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200076524580288200200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228912379355570010771 : Int) * 200076524580288200200 = (228912379355570010771 : Int) * 200076524580288200200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G025082C) = q11EdgeS000G025082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
