/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G032.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G032082X : Rat := ((738189760394549504569 : Rat) / 404445669809923405000)
def q11EdgeS004G032082Y : Rat := ((77634744722500000 : Rat) / 80889133961984681)
def q11EdgeS004G032082Xp : Rat := ((-86672920680150000 : Rat) / 80889133961984681)
def q11EdgeS004G032082Yp : Rat := ((10101388322705508051 : Rat) / 16177826792396936200)
theorem q11EdgeS004G032082X_exact : ellXq q11LiteralS004G032082C = q11EdgeS004G032082X := by
  have hBridge1 : q11LiteralS004G032082C = N3.frac (44110866038015319) (80889133961984681) := by simp only [q11LiteralS004G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (808891339619846810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (44110866038015319 : Int) * (808891339619846810000 : Int) = (563869200563949822777 : Int) * 10000 * 80889133961984681 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G032082C) = N3.frac (563869200563949822777) (808891339619846810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (808891339619846810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404445669809923405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 808891339619846810000 + (563869200563949822777 : Int) * 10000) * (404445669809923405000 : Int) = (738189760394549504569 : Int) * 10000 * 808891339619846810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G032082C)) = N3.frac (738189760394549504569) (404445669809923405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G032082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G032082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G032082C = N3.frac (738189760394549504569) (404445669809923405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G032082X = N3.frac (738189760394549504569) (404445669809923405000) := by simp only [q11EdgeS004G032082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (404445669809923405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (404445669809923405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (738189760394549504569 : Int) * 404445669809923405000 = (738189760394549504569 : Int) * 404445669809923405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G032082C = q11EdgeS004G032082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G032082Y_exact : ellYq q11LiteralS004G032082S = q11EdgeS004G032082Y := by
  have hBridge1 : q11LiteralS004G032082S = N3.frac (67803270500000000) (80889133961984681) := by simp only [q11LiteralS004G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (67803270500000000 : Int) * (80889133961984681 : Int) = (77634744722500000 : Int) * 200 * 80889133961984681 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G032082S) = N3.frac (77634744722500000) (80889133961984681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G032082S = (((229 : Rat) / 200) * q11LiteralS004G032082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G032082S = N3.frac (77634744722500000) (80889133961984681) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G032082Y = N3.frac (77634744722500000) (80889133961984681) := by simp only [q11EdgeS004G032082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (77634744722500000 : Int) * 80889133961984681 = (77634744722500000 : Int) * 80889133961984681 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G032082S = q11EdgeS004G032082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G032082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G032082S = q11EdgeS004G032082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G032082S = N3.frac (67803270500000000) (80889133961984681) := by simp only [q11LiteralS004G032082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (67803270500000000 : Int) * (80889133961984681 : Int) = (-86672920680150000 : Int) * 10000 * 80889133961984681 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G032082S) = N3.frac (-86672920680150000) (80889133961984681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G032082Xp = N3.frac (-86672920680150000) (80889133961984681) := by simp only [q11EdgeS004G032082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-86672920680150000 : Int) * 80889133961984681 = (-86672920680150000 : Int) * 80889133961984681 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G032082S) = q11EdgeS004G032082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G032082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G032082C = q11EdgeS004G032082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G032082C = N3.frac (44110866038015319) (80889133961984681) := by simp only [q11LiteralS004G032082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (80889133961984681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16177826792396936200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (44110866038015319 : Int) * (16177826792396936200 : Int) = (10101388322705508051 : Int) * 200 * 80889133961984681 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G032082C) = N3.frac (10101388322705508051) (16177826792396936200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G032082Yp = N3.frac (10101388322705508051) (16177826792396936200) := by simp only [q11EdgeS004G032082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16177826792396936200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16177826792396936200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10101388322705508051 : Int) * 16177826792396936200 = (10101388322705508051 : Int) * 16177826792396936200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G032082C) = q11EdgeS004G032082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
