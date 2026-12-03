/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G008.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G008082X : Rat := ((48097935662672689 : Rat) / 20200162032805000)
def q11EdgeS003G008082Y : Rat := ((916370980000 : Rat) / 4040032406561)
def q11EdgeS003G008082Xp : Rat := ((-1023054169200 : Rat) / 4040032406561)
def q11EdgeS003G008082Yp : Rat := ((906832578897531 : Rat) / 808006481312200)
theorem q11EdgeS003G008082X_exact : ellXq q11LiteralS003G008082C = q11EdgeS003G008082X := by
  have hBridge1 : q11LiteralS003G008082C = N3.frac (3959967593439) (4040032406561) := by simp only [q11LiteralS003G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40400324065610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (3959967593439 : Int) * (40400324065610000 : Int) = (50620265746930737 : Int) * 10000 * 4040032406561 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G008082C) = N3.frac (50620265746930737) (40400324065610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (40400324065610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (20200162032805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 40400324065610000 + (50620265746930737 : Int) * 10000) * (20200162032805000 : Int) = (48097935662672689 : Int) * 10000 * 40400324065610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G008082C)) = N3.frac (48097935662672689) (20200162032805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G008082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G008082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G008082C = N3.frac (48097935662672689) (20200162032805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := by simp only [q11EdgeS003G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (20200162032805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (20200162032805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (48097935662672689 : Int) * 20200162032805000 = (48097935662672689 : Int) * 20200162032805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G008082C = q11EdgeS003G008082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G008082Y_exact : ellYq q11LiteralS003G008082S = q11EdgeS003G008082Y := by
  have hBridge1 : q11LiteralS003G008082S = N3.frac (800324000000) (4040032406561) := by simp only [q11LiteralS003G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (800324000000 : Int) * (4040032406561 : Int) = (916370980000 : Int) * 200 * 4040032406561 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G008082S) = N3.frac (916370980000) (4040032406561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G008082S = (((229 : Rat) / 200) * q11LiteralS003G008082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G008082S = N3.frac (916370980000) (4040032406561) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := by simp only [q11EdgeS003G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (916370980000 : Int) * 4040032406561 = (916370980000 : Int) * 4040032406561 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G008082S = q11EdgeS003G008082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G008082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G008082S = q11EdgeS003G008082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G008082S = N3.frac (800324000000) (4040032406561) := by simp only [q11LiteralS003G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (800324000000 : Int) * (4040032406561 : Int) = (-1023054169200 : Int) * 10000 * 4040032406561 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G008082S) = N3.frac (-1023054169200) (4040032406561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G008082Xp = N3.frac (-1023054169200) (4040032406561) := by simp only [q11EdgeS003G008082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1023054169200 : Int) * 4040032406561 = (-1023054169200 : Int) * 4040032406561 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G008082S) = q11EdgeS003G008082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G008082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G008082C = q11EdgeS003G008082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G008082C = N3.frac (3959967593439) (4040032406561) := by simp only [q11LiteralS003G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4040032406561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (808006481312200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3959967593439 : Int) * (808006481312200 : Int) = (906832578897531 : Int) * 200 * 4040032406561 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G008082C) = N3.frac (906832578897531) (808006481312200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082Yp = N3.frac (906832578897531) (808006481312200) := by simp only [q11EdgeS003G008082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (808006481312200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (808006481312200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (906832578897531 : Int) * 808006481312200 = (906832578897531 : Int) * 808006481312200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G008082C) = q11EdgeS003G008082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
