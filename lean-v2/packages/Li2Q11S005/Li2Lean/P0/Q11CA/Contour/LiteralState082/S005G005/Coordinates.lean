/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G005.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G005082X : Rat := ((457792355160111760601 : Rat) / 356375797868763245000)
def q11EdgeS005G005082Y : Rat := ((80996312094000000 : Rat) / 71275159573752649)
def q11EdgeS005G005082Xp : Rat := ((-90425839082760000 : Rat) / 71275159573752649)
def q11EdgeS005G005082Yp : Rat := ((1997988457610643379 : Rat) / 14255031914750529800)
theorem q11EdgeS005G005082X_exact : ellXq q11LiteralS005G005082C = q11EdgeS005G005082X := by
  have hBridge1 : q11LiteralS005G005082C = N3.frac (8724840426247351) (71275159573752649) := by simp only [q11LiteralS005G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (712751595737526490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (8724840426247351 : Int) * (712751595737526490000 : Int) = (111529635168719887833 : Int) * 10000 * 71275159573752649 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G005082C) = N3.frac (111529635168719887833) (712751595737526490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (712751595737526490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 712751595737526490000 + (111529635168719887833 : Int) * 10000) * (356375797868763245000 : Int) = (457792355160111760601 : Int) * 10000 * 712751595737526490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G005082C)) = N3.frac (457792355160111760601) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G005082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G005082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G005082C = N3.frac (457792355160111760601) (356375797868763245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (457792355160111760601 : Int) * 356375797868763245000 = (457792355160111760601 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G005082C = q11EdgeS005G005082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G005082Y_exact : ellYq q11LiteralS005G005082S = q11EdgeS005G005082Y := by
  have hBridge1 : q11LiteralS005G005082S = N3.frac (70739137200000000) (71275159573752649) := by simp only [q11LiteralS005G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (70739137200000000 : Int) * (71275159573752649 : Int) = (80996312094000000 : Int) * 200 * 71275159573752649 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G005082S) = N3.frac (80996312094000000) (71275159573752649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G005082S = (((229 : Rat) / 200) * q11LiteralS005G005082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G005082S = N3.frac (80996312094000000) (71275159573752649) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * 71275159573752649 = (80996312094000000 : Int) * 71275159573752649 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G005082S = q11EdgeS005G005082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G005082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G005082S = q11EdgeS005G005082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G005082S = N3.frac (70739137200000000) (71275159573752649) := by simp only [q11LiteralS005G005082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (70739137200000000 : Int) * (71275159573752649 : Int) = (-90425839082760000 : Int) * 10000 * 71275159573752649 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G005082S) = N3.frac (-90425839082760000) (71275159573752649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G005082Xp = N3.frac (-90425839082760000) (71275159573752649) := by simp only [q11EdgeS005G005082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-90425839082760000 : Int) * 71275159573752649 = (-90425839082760000 : Int) * 71275159573752649 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G005082S) = q11EdgeS005G005082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G005082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G005082C = q11EdgeS005G005082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G005082C = N3.frac (8724840426247351) (71275159573752649) := by simp only [q11LiteralS005G005082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (8724840426247351 : Int) * (14255031914750529800 : Int) = (1997988457610643379 : Int) * 200 * 71275159573752649 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G005082C) = N3.frac (1997988457610643379) (14255031914750529800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082Yp = N3.frac (1997988457610643379) (14255031914750529800) := by simp only [q11EdgeS005G005082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14255031914750529800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1997988457610643379 : Int) * 14255031914750529800 = (1997988457610643379 : Int) * 14255031914750529800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G005082C) = q11EdgeS005G005082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
