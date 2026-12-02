/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G022.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G022082X : Rat := ((11909745459522814180769 : Rat) / 5813945009834792405000)
def q11EdgeS004G022082Y : Rat := ((923949027390000000 : Rat) / 1162789001966958481)
def q11EdgeS004G022082Xp : Rat := ((-1031514446910600000 : Rat) / 1162789001966958481)
def q11EdgeS004G022082Yp : Rat := ((191721318549566507851 : Rat) / 232557800393391696200)
theorem q11EdgeS004G022082X_exact : ellXq q11LiteralS004G022082C = q11EdgeS004G022082X := by
  have hBridge1 : q11LiteralS004G022082C = N3.frac (837210998033041519) (1162789001966958481) := by simp only [q11LiteralS004G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (11627890019669584810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (837210998033041519 : Int) * (11627890019669584810000 : Int) = (10702068187856369737377 : Int) * 10000 * 1162789001966958481 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G022082C) = N3.frac (10702068187856369737377) (11627890019669584810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11627890019669584810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5813945009834792405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 11627890019669584810000 + (10702068187856369737377 : Int) * 10000) * (5813945009834792405000 : Int) = (11909745459522814180769 : Int) * 10000 * 11627890019669584810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G022082C)) = N3.frac (11909745459522814180769) (5813945009834792405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G022082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G022082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G022082C = N3.frac (11909745459522814180769) (5813945009834792405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := by simp only [q11EdgeS004G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5813945009834792405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5813945009834792405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11909745459522814180769 : Int) * 5813945009834792405000 = (11909745459522814180769 : Int) * 5813945009834792405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G022082C = q11EdgeS004G022082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G022082Y_exact : ellYq q11LiteralS004G022082S = q11EdgeS004G022082Y := by
  have hBridge1 : q11LiteralS004G022082S = N3.frac (806942382000000000) (1162789001966958481) := by simp only [q11LiteralS004G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (806942382000000000 : Int) * (1162789001966958481 : Int) = (923949027390000000 : Int) * 200 * 1162789001966958481 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G022082S) = N3.frac (923949027390000000) (1162789001966958481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G022082S = (((229 : Rat) / 200) * q11LiteralS004G022082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G022082S = N3.frac (923949027390000000) (1162789001966958481) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := by simp only [q11EdgeS004G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (923949027390000000 : Int) * 1162789001966958481 = (923949027390000000 : Int) * 1162789001966958481 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G022082S = q11EdgeS004G022082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G022082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G022082S = q11EdgeS004G022082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G022082S = N3.frac (806942382000000000) (1162789001966958481) := by simp only [q11LiteralS004G022082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (806942382000000000 : Int) * (1162789001966958481 : Int) = (-1031514446910600000 : Int) * 10000 * 1162789001966958481 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G022082S) = N3.frac (-1031514446910600000) (1162789001966958481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G022082Xp = N3.frac (-1031514446910600000) (1162789001966958481) := by simp only [q11EdgeS004G022082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1031514446910600000 : Int) * 1162789001966958481 = (-1031514446910600000 : Int) * 1162789001966958481 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G022082S) = q11EdgeS004G022082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G022082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G022082C = q11EdgeS004G022082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G022082C = N3.frac (837210998033041519) (1162789001966958481) := by simp only [q11LiteralS004G022082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (232557800393391696200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (837210998033041519 : Int) * (232557800393391696200 : Int) = (191721318549566507851 : Int) * 200 * 1162789001966958481 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G022082C) = N3.frac (191721318549566507851) (232557800393391696200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082Yp = N3.frac (191721318549566507851) (232557800393391696200) := by simp only [q11EdgeS004G022082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (232557800393391696200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (232557800393391696200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (191721318549566507851 : Int) * 232557800393391696200 = (191721318549566507851 : Int) * 232557800393391696200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G022082C) = q11EdgeS004G022082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
