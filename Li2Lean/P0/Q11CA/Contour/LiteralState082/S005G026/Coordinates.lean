/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G026.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G026082X : Rat := ((1421624499227348399089 : Rat) / 11811754332707400805000)
def q11EdgeS005G026082Y : Rat := ((1664134848745000000 : Rat) / 2362350866541480161)
def q11EdgeS005G026082Xp : Rat := ((-1857872119782300000 : Rat) / 2362350866541480161)
def q11EdgeS005G026082Yp : Rat := ((-426478348437998956869 : Rat) / 472470173308296032200)
theorem q11EdgeS005G026082X_exact : ellXq q11LiteralS005G026082C = q11EdgeS005G026082X := by
  have hBridge1 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (23623508665414801610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-1862350866541480161 : Int) * (23623508665414801610000 : Int) = (-23806431126999740898063 : Int) * 10000 * 2362350866541480161 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G026082C) = N3.frac (-23806431126999740898063) (23623508665414801610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (23623508665414801610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 23623508665414801610000 + (-23806431126999740898063 : Int) * 10000) * (11811754332707400805000 : Int) = (1421624499227348399089 : Int) * 10000 * 23623508665414801610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G026082C)) = N3.frac (1421624499227348399089) (11811754332707400805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G026082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G026082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G026082C = N3.frac (1421624499227348399089) (11811754332707400805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G026082X = N3.frac (1421624499227348399089) (11811754332707400805000) := by simp only [q11EdgeS005G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11811754332707400805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1421624499227348399089 : Int) * 11811754332707400805000 = (1421624499227348399089 : Int) * 11811754332707400805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G026082C = q11EdgeS005G026082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G026082Y_exact : ellYq q11LiteralS005G026082S = q11EdgeS005G026082Y := by
  have hBridge1 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1453392881000000000 : Int) * (2362350866541480161 : Int) = (1664134848745000000 : Int) * 200 * 2362350866541480161 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G026082S) = N3.frac (1664134848745000000) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G026082S = (((229 : Rat) / 200) * q11LiteralS005G026082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G026082S = N3.frac (1664134848745000000) (2362350866541480161) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G026082Y = N3.frac (1664134848745000000) (2362350866541480161) := by simp only [q11EdgeS005G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1664134848745000000 : Int) * 2362350866541480161 = (1664134848745000000 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G026082S = q11EdgeS005G026082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G026082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G026082S = q11EdgeS005G026082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G026082S = N3.frac (1453392881000000000) (2362350866541480161) := by simp only [q11LiteralS005G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1453392881000000000 : Int) * (2362350866541480161 : Int) = (-1857872119782300000 : Int) * 10000 * 2362350866541480161 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G026082S) = N3.frac (-1857872119782300000) (2362350866541480161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G026082Xp = N3.frac (-1857872119782300000) (2362350866541480161) := by simp only [q11EdgeS005G026082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1857872119782300000 : Int) * 2362350866541480161 = (-1857872119782300000 : Int) * 2362350866541480161 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G026082S) = q11EdgeS005G026082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G026082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G026082C = q11EdgeS005G026082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G026082C = N3.frac (-1862350866541480161) (2362350866541480161) := by simp only [q11LiteralS005G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2362350866541480161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-1862350866541480161 : Int) * (472470173308296032200 : Int) = (-426478348437998956869 : Int) * 200 * 2362350866541480161 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G026082C) = N3.frac (-426478348437998956869) (472470173308296032200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G026082Yp = N3.frac (-426478348437998956869) (472470173308296032200) := by simp only [q11EdgeS005G026082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (472470173308296032200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-426478348437998956869 : Int) * 472470173308296032200 = (-426478348437998956869 : Int) * 472470173308296032200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G026082C) = q11EdgeS005G026082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
