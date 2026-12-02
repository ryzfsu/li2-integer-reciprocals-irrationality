/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G032.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G032082X : Rat := ((5737082081673448 : Rat) / 2385667853775625)
def q11EdgeS000G032082Y : Rat := ((217800468750 : Rat) / 3817068566041)
def q11EdgeS000G032082Xp : Rat := ((-243156628125 : Rat) / 3817068566041)
def q11EdgeS000G032082Yp : Rat := ((873022646032861 : Rat) / 763413713208200)
theorem q11EdgeS000G032082X_exact : ellXq q11LiteralS000G032082C = q11EdgeS000G032082X := by
  have hBridge1 : q11LiteralS000G032082C = N3.frac (3812325965209) (3817068566041) := by simp only [q11LiteralS000G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38170685660410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (3812325965209 : Int) * (38170685660410000 : Int) = (48732962813266647 : Int) * 10000 * 3817068566041 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G032082C) = N3.frac (48732962813266647) (38170685660410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (38170685660410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2385667853775625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 38170685660410000 + (48732962813266647 : Int) * 10000) * (2385667853775625 : Int) = (5737082081673448 : Int) * 10000 * 38170685660410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G032082C)) = N3.frac (5737082081673448) (2385667853775625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G032082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G032082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G032082C = N3.frac (5737082081673448) (2385667853775625) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := by simp only [q11EdgeS000G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (2385667853775625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2385667853775625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5737082081673448 : Int) * 2385667853775625 = (5737082081673448 : Int) * 2385667853775625 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G032082C = q11EdgeS000G032082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G032082Y_exact : ellYq q11LiteralS000G032082S = q11EdgeS000G032082Y := by
  have hBridge1 : q11LiteralS000G032082S = N3.frac (190218750000) (3817068566041) := by simp only [q11LiteralS000G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (190218750000 : Int) * (3817068566041 : Int) = (217800468750 : Int) * 200 * 3817068566041 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G032082S) = N3.frac (217800468750) (3817068566041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G032082S = (((229 : Rat) / 200) * q11LiteralS000G032082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G032082S = N3.frac (217800468750) (3817068566041) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := by simp only [q11EdgeS000G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (217800468750 : Int) * 3817068566041 = (217800468750 : Int) * 3817068566041 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G032082S = q11EdgeS000G032082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G032082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G032082S = q11EdgeS000G032082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G032082S = N3.frac (190218750000) (3817068566041) := by simp only [q11LiteralS000G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (190218750000 : Int) * (3817068566041 : Int) = (-243156628125 : Int) * 10000 * 3817068566041 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G032082S) = N3.frac (-243156628125) (3817068566041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G032082Xp = N3.frac (-243156628125) (3817068566041) := by simp only [q11EdgeS000G032082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-243156628125 : Int) * 3817068566041 = (-243156628125 : Int) * 3817068566041 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G032082S) = q11EdgeS000G032082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G032082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G032082C = q11EdgeS000G032082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G032082C = N3.frac (3812325965209) (3817068566041) := by simp only [q11LiteralS000G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3817068566041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (763413713208200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3812325965209 : Int) * (763413713208200 : Int) = (873022646032861 : Int) * 200 * 3817068566041 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G032082C) = N3.frac (873022646032861) (763413713208200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082Yp = N3.frac (873022646032861) (763413713208200) := by simp only [q11EdgeS000G032082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (763413713208200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (763413713208200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (873022646032861 : Int) * 763413713208200 = (873022646032861 : Int) * 763413713208200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G032082C) = q11EdgeS000G032082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
