/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G036.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G036082X : Rat := ((46989877209039669481 : Rat) / 19598645412518845000)
def q11EdgeS001G036082Y : Rat := ((525467264375000 : Rat) / 3919729082503769)
def q11EdgeS001G036082Xp : Rat := ((-586641750262500 : Rat) / 3919729082503769)
def q11EdgeS001G036082Yp : Rat := ((891444540106636899 : Rat) / 783945816500753800)
theorem q11EdgeS001G036082X_exact : ellXq q11LiteralS001G036082C = q11EdgeS001G036082X := by
  have hBridge1 : q11LiteralS001G036082C = N3.frac (3892770917496231) (3919729082503769) := by simp only [q11LiteralS001G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (39197290825037690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (3892770917496231 : Int) * (39197290825037690000 : Int) = (49761290638354320873 : Int) * 10000 * 3919729082503769 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G036082C) = N3.frac (49761290638354320873) (39197290825037690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (39197290825037690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19598645412518845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 39197290825037690000 + (49761290638354320873 : Int) * 10000) * (19598645412518845000 : Int) = (46989877209039669481 : Int) * 10000 * 39197290825037690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G036082C)) = N3.frac (46989877209039669481) (19598645412518845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G036082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G036082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G036082C = N3.frac (46989877209039669481) (19598645412518845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := by simp only [q11EdgeS001G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (19598645412518845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19598645412518845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (46989877209039669481 : Int) * 19598645412518845000 = (46989877209039669481 : Int) * 19598645412518845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G036082C = q11EdgeS001G036082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G036082Y_exact : ellYq q11LiteralS001G036082S = q11EdgeS001G036082Y := by
  have hBridge1 : q11LiteralS001G036082S = N3.frac (458923375000000) (3919729082503769) := by simp only [q11LiteralS001G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (458923375000000 : Int) * (3919729082503769 : Int) = (525467264375000 : Int) * 200 * 3919729082503769 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G036082S) = N3.frac (525467264375000) (3919729082503769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G036082S = (((229 : Rat) / 200) * q11LiteralS001G036082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G036082S = N3.frac (525467264375000) (3919729082503769) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := by simp only [q11EdgeS001G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (525467264375000 : Int) * 3919729082503769 = (525467264375000 : Int) * 3919729082503769 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G036082S = q11EdgeS001G036082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G036082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G036082S = q11EdgeS001G036082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G036082S = N3.frac (458923375000000) (3919729082503769) := by simp only [q11LiteralS001G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (458923375000000 : Int) * (3919729082503769 : Int) = (-586641750262500 : Int) * 10000 * 3919729082503769 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G036082S) = N3.frac (-586641750262500) (3919729082503769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G036082Xp = N3.frac (-586641750262500) (3919729082503769) := by simp only [q11EdgeS001G036082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-586641750262500 : Int) * 3919729082503769 = (-586641750262500 : Int) * 3919729082503769 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G036082S) = q11EdgeS001G036082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G036082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G036082C = q11EdgeS001G036082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G036082C = N3.frac (3892770917496231) (3919729082503769) := by simp only [q11LiteralS001G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3919729082503769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (783945816500753800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3892770917496231 : Int) * (783945816500753800 : Int) = (891444540106636899 : Int) * 200 * 3919729082503769 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G036082C) = N3.frac (891444540106636899) (783945816500753800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082Yp = N3.frac (891444540106636899) (783945816500753800) := by simp only [q11EdgeS001G036082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (783945816500753800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (783945816500753800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (891444540106636899 : Int) * 783945816500753800 = (891444540106636899 : Int) * 783945816500753800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G036082C) = q11EdgeS001G036082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
