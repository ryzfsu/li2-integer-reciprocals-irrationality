/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G016.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G016082X : Rat := ((187816955802990984889 : Rat) / 79343669753721805000)
def q11EdgeS003G016082Y : Rat := ((4468929561250000 : Rat) / 15868733950744361)
def q11EdgeS003G016082Xp : Rat := ((-4989198828075000 : Rat) / 15868733950744361)
def q11EdgeS003G016082Yp : Rat := ((3522309925279541331 : Rat) / 3173746790148872200)
theorem q11EdgeS003G016082X_exact : ellXq q11LiteralS003G016082C = q11EdgeS003G016082X := by
  have hBridge1 : q11LiteralS003G016082C = N3.frac (15381266049255639) (15868733950744361) := by simp only [q11LiteralS003G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (158687339507443610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15381266049255639 : Int) * (158687339507443610000 : Int) = (196618723907634833337 : Int) * 10000 * 15868733950744361 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G016082C) = N3.frac (196618723907634833337) (158687339507443610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (158687339507443610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (79343669753721805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 158687339507443610000 + (196618723907634833337 : Int) * 10000) * (79343669753721805000 : Int) = (187816955802990984889 : Int) * 10000 * 158687339507443610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G016082C)) = N3.frac (187816955802990984889) (79343669753721805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G016082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G016082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G016082C = N3.frac (187816955802990984889) (79343669753721805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G016082X = N3.frac (187816955802990984889) (79343669753721805000) := by simp only [q11EdgeS003G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (79343669753721805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (79343669753721805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187816955802990984889 : Int) * 79343669753721805000 = (187816955802990984889 : Int) * 79343669753721805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G016082C = q11EdgeS003G016082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G016082Y_exact : ellYq q11LiteralS003G016082S = q11EdgeS003G016082Y := by
  have hBridge1 : q11LiteralS003G016082S = N3.frac (3902995250000000) (15868733950744361) := by simp only [q11LiteralS003G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3902995250000000 : Int) * (15868733950744361 : Int) = (4468929561250000 : Int) * 200 * 15868733950744361 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G016082S) = N3.frac (4468929561250000) (15868733950744361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G016082S = (((229 : Rat) / 200) * q11LiteralS003G016082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G016082S = N3.frac (4468929561250000) (15868733950744361) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G016082Y = N3.frac (4468929561250000) (15868733950744361) := by simp only [q11EdgeS003G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4468929561250000 : Int) * 15868733950744361 = (4468929561250000 : Int) * 15868733950744361 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G016082S = q11EdgeS003G016082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G016082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G016082S = q11EdgeS003G016082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G016082S = N3.frac (3902995250000000) (15868733950744361) := by simp only [q11LiteralS003G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (3902995250000000 : Int) * (15868733950744361 : Int) = (-4989198828075000 : Int) * 10000 * 15868733950744361 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G016082S) = N3.frac (-4989198828075000) (15868733950744361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G016082Xp = N3.frac (-4989198828075000) (15868733950744361) := by simp only [q11EdgeS003G016082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4989198828075000 : Int) * 15868733950744361 = (-4989198828075000 : Int) * 15868733950744361 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G016082S) = q11EdgeS003G016082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G016082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G016082C = q11EdgeS003G016082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G016082C = N3.frac (15381266049255639) (15868733950744361) := by simp only [q11LiteralS003G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15868733950744361 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3173746790148872200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15381266049255639 : Int) * (3173746790148872200 : Int) = (3522309925279541331 : Int) * 200 * 15868733950744361 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G016082C) = N3.frac (3522309925279541331) (3173746790148872200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G016082Yp = N3.frac (3522309925279541331) (3173746790148872200) := by simp only [q11EdgeS003G016082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3173746790148872200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3173746790148872200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3522309925279541331 : Int) * 3173746790148872200 = (3522309925279541331 : Int) * 3173746790148872200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G016082C) = q11EdgeS003G016082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
