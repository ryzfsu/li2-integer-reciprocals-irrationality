/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G014.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G014082X : Rat := ((187938137662291556521 : Rat) / 78536866429483645000)
def q11EdgeS002G014082Y : Rat := ((2597997271250000 : Rat) / 15707373285896729)
def q11EdgeS002G014082Xp : Rat := ((-2900454071475000 : Rat) / 15707373285896729)
def q11EdgeS002G014082Yp : Rat := ((3559261517529649059 : Rat) / 3141474657179345800)
theorem q11EdgeS002G014082X_exact : ellXq q11LiteralS002G014082C = q11EdgeS002G014082X := by
  have hBridge1 : q11LiteralS002G014082C = N3.frac (15542626714103271) (15707373285896729) := by simp only [q11LiteralS002G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (157073732858967290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15542626714103271 : Int) * (157073732858967290000 : Int) = (198681397286382113193 : Int) * 10000 * 15707373285896729 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G014082C) = N3.frac (198681397286382113193) (157073732858967290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (157073732858967290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78536866429483645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 157073732858967290000 + (198681397286382113193 : Int) * 10000) * (78536866429483645000 : Int) = (187938137662291556521 : Int) * 10000 * 157073732858967290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G014082C)) = N3.frac (187938137662291556521) (78536866429483645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G014082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G014082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G014082C = N3.frac (187938137662291556521) (78536866429483645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G014082X = N3.frac (187938137662291556521) (78536866429483645000) := by simp only [q11EdgeS002G014082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (78536866429483645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78536866429483645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187938137662291556521 : Int) * 78536866429483645000 = (187938137662291556521 : Int) * 78536866429483645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G014082C = q11EdgeS002G014082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G014082Y_exact : ellYq q11LiteralS002G014082S = q11EdgeS002G014082Y := by
  have hBridge1 : q11LiteralS002G014082S = N3.frac (2268993250000000) (15707373285896729) := by simp only [q11LiteralS002G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2268993250000000 : Int) * (15707373285896729 : Int) = (2597997271250000 : Int) * 200 * 15707373285896729 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G014082S) = N3.frac (2597997271250000) (15707373285896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G014082S = (((229 : Rat) / 200) * q11LiteralS002G014082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G014082S = N3.frac (2597997271250000) (15707373285896729) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G014082Y = N3.frac (2597997271250000) (15707373285896729) := by simp only [q11EdgeS002G014082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2597997271250000 : Int) * 15707373285896729 = (2597997271250000 : Int) * 15707373285896729 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G014082S = q11EdgeS002G014082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G014082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G014082S = q11EdgeS002G014082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G014082S = N3.frac (2268993250000000) (15707373285896729) := by simp only [q11LiteralS002G014082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2268993250000000 : Int) * (15707373285896729 : Int) = (-2900454071475000 : Int) * 10000 * 15707373285896729 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G014082S) = N3.frac (-2900454071475000) (15707373285896729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G014082Xp = N3.frac (-2900454071475000) (15707373285896729) := by simp only [q11EdgeS002G014082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2900454071475000 : Int) * 15707373285896729 = (-2900454071475000 : Int) * 15707373285896729 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G014082S) = q11EdgeS002G014082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G014082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G014082C = q11EdgeS002G014082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G014082C = N3.frac (15542626714103271) (15707373285896729) := by simp only [q11LiteralS002G014082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15707373285896729 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3141474657179345800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15542626714103271 : Int) * (3141474657179345800 : Int) = (3559261517529649059 : Int) * 200 * 15707373285896729 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G014082C) = N3.frac (3559261517529649059) (3141474657179345800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G014082Yp = N3.frac (3559261517529649059) (3141474657179345800) := by simp only [q11EdgeS002G014082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3141474657179345800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3141474657179345800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3559261517529649059 : Int) * 3141474657179345800 = (3559261517529649059 : Int) * 3141474657179345800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G014082C) = q11EdgeS002G014082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
