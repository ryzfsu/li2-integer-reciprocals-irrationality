/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G021.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G021082X : Rat := ((12017173790631039121921 : Rat) / 5098709782749406645000)
def q11EdgeS003G021082Y : Rat := ((321758907170000000 : Rat) / 1019741956549881329)
def q11EdgeS003G021082Xp : Rat := ((-359217826231800000 : Rat) / 1019741956549881329)
def q11EdgeS003G021082Yp : Rat := ((224479091950077175659 : Rat) / 203948391309976265800)
theorem q11EdgeS003G021082X_exact : ellXq q11LiteralS003G021082C = q11EdgeS003G021082X := by
  have hBridge1 : q11LiteralS003G021082C = N3.frac (980258043450118671) (1019741956549881329) := by simp only [q11LiteralS003G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10197419565498813290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (980258043450118671 : Int) * (10197419565498813290000 : Int) = (12530638569422866971393 : Int) * 10000 * 1019741956549881329 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G021082C) = N3.frac (12530638569422866971393) (10197419565498813290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10197419565498813290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5098709782749406645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10197419565498813290000 + (12530638569422866971393 : Int) * 10000) * (5098709782749406645000 : Int) = (12017173790631039121921 : Int) * 10000 * 10197419565498813290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G021082C)) = N3.frac (12017173790631039121921) (5098709782749406645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G021082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G021082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G021082C = N3.frac (12017173790631039121921) (5098709782749406645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G021082X = N3.frac (12017173790631039121921) (5098709782749406645000) := by simp only [q11EdgeS003G021082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5098709782749406645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5098709782749406645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12017173790631039121921 : Int) * 5098709782749406645000 = (12017173790631039121921 : Int) * 5098709782749406645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G021082C = q11EdgeS003G021082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G021082Y_exact : ellYq q11LiteralS003G021082S = q11EdgeS003G021082Y := by
  have hBridge1 : q11LiteralS003G021082S = N3.frac (281012146000000000) (1019741956549881329) := by simp only [q11LiteralS003G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (281012146000000000 : Int) * (1019741956549881329 : Int) = (321758907170000000 : Int) * 200 * 1019741956549881329 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G021082S) = N3.frac (321758907170000000) (1019741956549881329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G021082S = (((229 : Rat) / 200) * q11LiteralS003G021082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G021082S = N3.frac (321758907170000000) (1019741956549881329) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G021082Y = N3.frac (321758907170000000) (1019741956549881329) := by simp only [q11EdgeS003G021082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (321758907170000000 : Int) * 1019741956549881329 = (321758907170000000 : Int) * 1019741956549881329 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G021082S = q11EdgeS003G021082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G021082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G021082S = q11EdgeS003G021082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G021082S = N3.frac (281012146000000000) (1019741956549881329) := by simp only [q11LiteralS003G021082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (281012146000000000 : Int) * (1019741956549881329 : Int) = (-359217826231800000 : Int) * 10000 * 1019741956549881329 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G021082S) = N3.frac (-359217826231800000) (1019741956549881329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G021082Xp = N3.frac (-359217826231800000) (1019741956549881329) := by simp only [q11EdgeS003G021082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-359217826231800000 : Int) * 1019741956549881329 = (-359217826231800000 : Int) * 1019741956549881329 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G021082S) = q11EdgeS003G021082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G021082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G021082C = q11EdgeS003G021082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G021082C = N3.frac (980258043450118671) (1019741956549881329) := by simp only [q11LiteralS003G021082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1019741956549881329 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (203948391309976265800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (980258043450118671 : Int) * (203948391309976265800 : Int) = (224479091950077175659 : Int) * 200 * 1019741956549881329 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G021082C) = N3.frac (224479091950077175659) (203948391309976265800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G021082Yp = N3.frac (224479091950077175659) (203948391309976265800) := by simp only [q11EdgeS003G021082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (203948391309976265800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (203948391309976265800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (224479091950077175659 : Int) * 203948391309976265800 = (224479091950077175659 : Int) * 203948391309976265800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G021082C) = q11EdgeS003G021082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
