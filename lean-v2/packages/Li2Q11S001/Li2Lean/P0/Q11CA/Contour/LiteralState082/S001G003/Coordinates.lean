/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G003.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G003082X : Rat := ((751947712159329223561 : Rat) / 312848121442548445000)
def q11EdgeS001G003082Y : Rat := ((4777006982500000 : Rat) / 62569624288509689)
def q11EdgeS001G003082Xp : Rat := ((-5333142380550000 : Rat) / 62569624288509689)
def q11EdgeS001G003082Yp : Rat := ((14296556037931281219 : Rat) / 12513924857701937800)
theorem q11EdgeS001G003082X_exact : ellXq q11LiteralS001G003082C = q11EdgeS001G003082X := by
  have hBridge1 : q11LiteralS001G003082C = N3.frac (62430375711490311) (62569624288509689) := by simp only [q11LiteralS001G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (625696242885096890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (62430375711490311 : Int) * (625696242885096890000 : Int) = (798047492719980645513 : Int) * 10000 * 62569624288509689 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G003082C) = N3.frac (798047492719980645513) (625696242885096890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (625696242885096890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (312848121442548445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 625696242885096890000 + (798047492719980645513 : Int) * 10000) * (312848121442548445000 : Int) = (751947712159329223561 : Int) * 10000 * 625696242885096890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G003082C)) = N3.frac (751947712159329223561) (312848121442548445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G003082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G003082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G003082C = N3.frac (751947712159329223561) (312848121442548445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G003082X = N3.frac (751947712159329223561) (312848121442548445000) := by simp only [q11EdgeS001G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (312848121442548445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (312848121442548445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751947712159329223561 : Int) * 312848121442548445000 = (751947712159329223561 : Int) * 312848121442548445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G003082C = q11EdgeS001G003082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G003082Y_exact : ellYq q11LiteralS001G003082S = q11EdgeS001G003082Y := by
  have hBridge1 : q11LiteralS001G003082S = N3.frac (4172058500000000) (62569624288509689) := by simp only [q11LiteralS001G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4172058500000000 : Int) * (62569624288509689 : Int) = (4777006982500000 : Int) * 200 * 62569624288509689 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G003082S) = N3.frac (4777006982500000) (62569624288509689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G003082S = (((229 : Rat) / 200) * q11LiteralS001G003082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G003082S = N3.frac (4777006982500000) (62569624288509689) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G003082Y = N3.frac (4777006982500000) (62569624288509689) := by simp only [q11EdgeS001G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4777006982500000 : Int) * 62569624288509689 = (4777006982500000 : Int) * 62569624288509689 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G003082S = q11EdgeS001G003082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G003082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G003082S = q11EdgeS001G003082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G003082S = N3.frac (4172058500000000) (62569624288509689) := by simp only [q11LiteralS001G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4172058500000000 : Int) * (62569624288509689 : Int) = (-5333142380550000 : Int) * 10000 * 62569624288509689 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G003082S) = N3.frac (-5333142380550000) (62569624288509689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G003082Xp = N3.frac (-5333142380550000) (62569624288509689) := by simp only [q11EdgeS001G003082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5333142380550000 : Int) * 62569624288509689 = (-5333142380550000 : Int) * 62569624288509689 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G003082S) = q11EdgeS001G003082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G003082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G003082C = q11EdgeS001G003082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G003082C = N3.frac (62430375711490311) (62569624288509689) := by simp only [q11LiteralS001G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (62569624288509689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12513924857701937800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (62430375711490311 : Int) * (12513924857701937800 : Int) = (14296556037931281219 : Int) * 200 * 62569624288509689 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G003082C) = N3.frac (14296556037931281219) (12513924857701937800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G003082Yp = N3.frac (14296556037931281219) (12513924857701937800) := by simp only [q11EdgeS001G003082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12513924857701937800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12513924857701937800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14296556037931281219 : Int) * 12513924857701937800 = (14296556037931281219 : Int) * 12513924857701937800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G003082C) = q11EdgeS001G003082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
