/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G030.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G030082X : Rat := ((751661227978841587081 : Rat) / 314755472843930845000)
def q11EdgeS002G030082Y : Rat := ((12159320057500000 : Rat) / 62951094568786169)
def q11EdgeS002G030082Xp : Rat := ((-13574898541050000 : Rat) / 62951094568786169)
def q11EdgeS002G030082Yp : Rat := ((14209199343747967299 : Rat) / 12590218913757233800)
theorem q11EdgeS002G030082X_exact : ellXq q11LiteralS002G030082C = q11EdgeS002G030082X := by
  have hBridge1 : q11LiteralS002G030082C = N3.frac (62048905431213831) (62951094568786169) := by simp only [q11LiteralS002G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (629510945687861690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62048905431213831 : Int) * (629510945687861690000 : Int) = (793171158127206401673 : Int) * 10000 * 62951094568786169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G030082C) = N3.frac (793171158127206401673) (629510945687861690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (629510945687861690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (314755472843930845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 629510945687861690000 + (793171158127206401673 : Int) * 10000) * (314755472843930845000 : Int) = (751661227978841587081 : Int) * 10000 * 629510945687861690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G030082C)) = N3.frac (751661227978841587081) (314755472843930845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G030082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G030082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G030082C = N3.frac (751661227978841587081) (314755472843930845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G030082X = N3.frac (751661227978841587081) (314755472843930845000) := by simp only [q11EdgeS002G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (314755472843930845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (314755472843930845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751661227978841587081 : Int) * 314755472843930845000 = (751661227978841587081 : Int) * 314755472843930845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G030082C = q11EdgeS002G030082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G030082Y_exact : ellYq q11LiteralS002G030082S = q11EdgeS002G030082Y := by
  have hBridge1 : q11LiteralS002G030082S = N3.frac (10619493500000000) (62951094568786169) := by simp only [q11LiteralS002G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (10619493500000000 : Int) * (62951094568786169 : Int) = (12159320057500000 : Int) * 200 * 62951094568786169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G030082S) = N3.frac (12159320057500000) (62951094568786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G030082S = (((229 : Rat) / 200) * q11LiteralS002G030082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G030082S = N3.frac (12159320057500000) (62951094568786169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G030082Y = N3.frac (12159320057500000) (62951094568786169) := by simp only [q11EdgeS002G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12159320057500000 : Int) * 62951094568786169 = (12159320057500000 : Int) * 62951094568786169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G030082S = q11EdgeS002G030082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G030082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G030082S = q11EdgeS002G030082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G030082S = N3.frac (10619493500000000) (62951094568786169) := by simp only [q11LiteralS002G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (10619493500000000 : Int) * (62951094568786169 : Int) = (-13574898541050000 : Int) * 10000 * 62951094568786169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G030082S) = N3.frac (-13574898541050000) (62951094568786169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G030082Xp = N3.frac (-13574898541050000) (62951094568786169) := by simp only [q11EdgeS002G030082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-13574898541050000 : Int) * 62951094568786169 = (-13574898541050000 : Int) * 62951094568786169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G030082S) = q11EdgeS002G030082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G030082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G030082C = q11EdgeS002G030082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G030082C = N3.frac (62048905431213831) (62951094568786169) := by simp only [q11LiteralS002G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62951094568786169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12590218913757233800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62048905431213831 : Int) * (12590218913757233800 : Int) = (14209199343747967299 : Int) * 200 * 62951094568786169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G030082C) = N3.frac (14209199343747967299) (12590218913757233800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G030082Yp = N3.frac (14209199343747967299) (12590218913757233800) := by simp only [q11EdgeS002G030082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12590218913757233800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12590218913757233800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14209199343747967299 : Int) * 12590218913757233800 = (14209199343747967299 : Int) * 12590218913757233800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G030082C) = q11EdgeS002G030082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
