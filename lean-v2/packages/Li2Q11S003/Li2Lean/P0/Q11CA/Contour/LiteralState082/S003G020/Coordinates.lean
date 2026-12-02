/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G020.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G020082X : Rat := ((3004456602282025746769 : Rat) / 1273591196524462405000)
def q11EdgeS003G020082Y : Rat := ((78649409945000000 : Rat) / 254718239304892481)
def q11EdgeS003G020082Xp : Rat := ((-87805712430300000 : Rat) / 254718239304892481)
def q11EdgeS003G020082Yp : Rat := ((56169523199179621851 : Rat) / 50943647860978496200)
theorem q11EdgeS003G020082X_exact : ellXq q11LiteralS003G020082C = q11EdgeS003G020082X := by
  have hBridge1 : q11LiteralS003G020082C = N3.frac (245281760695107519) (254718239304892481) := by simp only [q11LiteralS003G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2547182393048924810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (245281760695107519 : Int) * (2547182393048924810000 : Int) = (3135436746965559415377 : Int) * 10000 * 254718239304892481 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G020082C) = N3.frac (3135436746965559415377) (2547182393048924810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2547182393048924810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1273591196524462405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2547182393048924810000 + (3135436746965559415377 : Int) * 10000) * (1273591196524462405000 : Int) = (3004456602282025746769 : Int) * 10000 * 2547182393048924810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G020082C)) = N3.frac (3004456602282025746769) (1273591196524462405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G020082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G020082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G020082C = N3.frac (3004456602282025746769) (1273591196524462405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G020082X = N3.frac (3004456602282025746769) (1273591196524462405000) := by simp only [q11EdgeS003G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1273591196524462405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1273591196524462405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3004456602282025746769 : Int) * 1273591196524462405000 = (3004456602282025746769 : Int) * 1273591196524462405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G020082C = q11EdgeS003G020082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G020082Y_exact : ellYq q11LiteralS003G020082S = q11EdgeS003G020082Y := by
  have hBridge1 : q11LiteralS003G020082S = N3.frac (68689441000000000) (254718239304892481) := by simp only [q11LiteralS003G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (68689441000000000 : Int) * (254718239304892481 : Int) = (78649409945000000 : Int) * 200 * 254718239304892481 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G020082S) = N3.frac (78649409945000000) (254718239304892481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G020082S = (((229 : Rat) / 200) * q11LiteralS003G020082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G020082S = N3.frac (78649409945000000) (254718239304892481) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G020082Y = N3.frac (78649409945000000) (254718239304892481) := by simp only [q11EdgeS003G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (78649409945000000 : Int) * 254718239304892481 = (78649409945000000 : Int) * 254718239304892481 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G020082S = q11EdgeS003G020082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G020082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G020082S = q11EdgeS003G020082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G020082S = N3.frac (68689441000000000) (254718239304892481) := by simp only [q11LiteralS003G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (68689441000000000 : Int) * (254718239304892481 : Int) = (-87805712430300000 : Int) * 10000 * 254718239304892481 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G020082S) = N3.frac (-87805712430300000) (254718239304892481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G020082Xp = N3.frac (-87805712430300000) (254718239304892481) := by simp only [q11EdgeS003G020082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-87805712430300000 : Int) * 254718239304892481 = (-87805712430300000 : Int) * 254718239304892481 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G020082S) = q11EdgeS003G020082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G020082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G020082C = q11EdgeS003G020082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G020082C = N3.frac (245281760695107519) (254718239304892481) := by simp only [q11LiteralS003G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (254718239304892481 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50943647860978496200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (245281760695107519 : Int) * (50943647860978496200 : Int) = (56169523199179621851 : Int) * 200 * 254718239304892481 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G020082C) = N3.frac (56169523199179621851) (50943647860978496200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G020082Yp = N3.frac (56169523199179621851) (50943647860978496200) := by simp only [q11EdgeS003G020082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50943647860978496200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50943647860978496200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56169523199179621851 : Int) * 50943647860978496200 = (56169523199179621851 : Int) * 50943647860978496200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G020082C) = q11EdgeS003G020082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
