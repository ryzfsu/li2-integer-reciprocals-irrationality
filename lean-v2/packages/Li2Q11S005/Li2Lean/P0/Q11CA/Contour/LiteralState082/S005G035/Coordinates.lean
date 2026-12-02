/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G035.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G035082X : Rat := ((-30645698831623649231 : Rat) / 257224193286442405000)
def q11EdgeS005G035082Y : Rat := ((12906014002750000 : Rat) / 51444838657288481)
def q11EdgeS005G035082Xp : Rat := ((-14408522008485000 : Rat) / 51444838657288481)
def q11EdgeS005G035082Yp : Rat := ((-11494618052519062149 : Rat) / 10288967731457696200)
theorem q11EdgeS005G035082X_exact : ellXq q11LiteralS005G035082C = q11EdgeS005G035082X := by
  have hBridge1 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (514448386572884810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-50194838657288481 : Int) * (514448386572884810000 : Int) = (-641640622556118652623 : Int) * 10000 * 51444838657288481 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G035082C) = N3.frac (-641640622556118652623) (514448386572884810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (514448386572884810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 514448386572884810000 + (-641640622556118652623 : Int) * 10000) * (257224193286442405000 : Int) = (-30645698831623649231 : Int) * 10000 * 514448386572884810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G035082C)) = N3.frac (-30645698831623649231) (257224193286442405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G035082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G035082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G035082C = N3.frac (-30645698831623649231) (257224193286442405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G035082X = N3.frac (-30645698831623649231) (257224193286442405000) := by simp only [q11EdgeS005G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (257224193286442405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-30645698831623649231 : Int) * 257224193286442405000 = (-30645698831623649231 : Int) * 257224193286442405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G035082C = q11EdgeS005G035082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G035082Y_exact : ellYq q11LiteralS005G035082S = q11EdgeS005G035082Y := by
  have hBridge1 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (11271627950000000 : Int) * (51444838657288481 : Int) = (12906014002750000 : Int) * 200 * 51444838657288481 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G035082S) = N3.frac (12906014002750000) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G035082S = (((229 : Rat) / 200) * q11LiteralS005G035082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G035082S = N3.frac (12906014002750000) (51444838657288481) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G035082Y = N3.frac (12906014002750000) (51444838657288481) := by simp only [q11EdgeS005G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (12906014002750000 : Int) * 51444838657288481 = (12906014002750000 : Int) * 51444838657288481 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G035082S = q11EdgeS005G035082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G035082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G035082S = q11EdgeS005G035082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G035082S = N3.frac (11271627950000000) (51444838657288481) := by simp only [q11LiteralS005G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (11271627950000000 : Int) * (51444838657288481 : Int) = (-14408522008485000 : Int) * 10000 * 51444838657288481 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G035082S) = N3.frac (-14408522008485000) (51444838657288481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G035082Xp = N3.frac (-14408522008485000) (51444838657288481) := by simp only [q11EdgeS005G035082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-14408522008485000 : Int) * 51444838657288481 = (-14408522008485000 : Int) * 51444838657288481 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G035082S) = q11EdgeS005G035082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G035082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G035082C = q11EdgeS005G035082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G035082C = N3.frac (-50194838657288481) (51444838657288481) := by simp only [q11LiteralS005G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (51444838657288481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-50194838657288481 : Int) * (10288967731457696200 : Int) = (-11494618052519062149 : Int) * 200 * 51444838657288481 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G035082C) = N3.frac (-11494618052519062149) (10288967731457696200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G035082Yp = N3.frac (-11494618052519062149) (10288967731457696200) := by simp only [q11EdgeS005G035082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10288967731457696200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-11494618052519062149 : Int) * 10288967731457696200 = (-11494618052519062149 : Int) * 10288967731457696200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G035082C) = q11EdgeS005G035082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
