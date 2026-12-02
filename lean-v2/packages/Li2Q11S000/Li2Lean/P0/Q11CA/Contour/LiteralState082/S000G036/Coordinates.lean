/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G036.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G036082X : Rat := ((481256444493095870201 : Rat) / 200156827609215245000)
def q11EdgeS000G036082Y : Rat := ((2565025794000000 : Rat) / 40031365521843049)
def q11EdgeS000G036082Xp : Rat := ((-2863644080760000 : Rat) / 40031365521843049)
def q11EdgeS000G036082Yp : Rat := ((9152817295497941779 : Rat) / 8006273104368609800)
theorem q11EdgeS000G036082X_exact : ellXq q11LiteralS000G036082C = q11EdgeS000G036082X := by
  have hBridge1 : q11LiteralS000G036082C = N3.frac (39968634478156951) (40031365521843049) := by simp only [q11LiteralS000G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (400313655218430490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39968634478156951 : Int) * (400313655218430490000 : Int) = (510919054534280304633 : Int) * 10000 * 40031365521843049 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G036082C) = N3.frac (510919054534280304633) (400313655218430490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (400313655218430490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200156827609215245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 400313655218430490000 + (510919054534280304633 : Int) * 10000) * (200156827609215245000 : Int) = (481256444493095870201 : Int) * 10000 * 400313655218430490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G036082C)) = N3.frac (481256444493095870201) (200156827609215245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G036082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G036082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G036082C = N3.frac (481256444493095870201) (200156827609215245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := by simp only [q11EdgeS000G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (200156827609215245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200156827609215245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481256444493095870201 : Int) * 200156827609215245000 = (481256444493095870201 : Int) * 200156827609215245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G036082C = q11EdgeS000G036082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G036082Y_exact : ellYq q11LiteralS000G036082S = q11EdgeS000G036082Y := by
  have hBridge1 : q11LiteralS000G036082S = N3.frac (2240197200000000) (40031365521843049) := by simp only [q11LiteralS000G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2240197200000000 : Int) * (40031365521843049 : Int) = (2565025794000000 : Int) * 200 * 40031365521843049 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G036082S) = N3.frac (2565025794000000) (40031365521843049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G036082S = (((229 : Rat) / 200) * q11LiteralS000G036082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G036082S = N3.frac (2565025794000000) (40031365521843049) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := by simp only [q11EdgeS000G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2565025794000000 : Int) * 40031365521843049 = (2565025794000000 : Int) * 40031365521843049 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G036082S = q11EdgeS000G036082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G036082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G036082S = q11EdgeS000G036082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G036082S = N3.frac (2240197200000000) (40031365521843049) := by simp only [q11LiteralS000G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2240197200000000 : Int) * (40031365521843049 : Int) = (-2863644080760000 : Int) * 10000 * 40031365521843049 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G036082S) = N3.frac (-2863644080760000) (40031365521843049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G036082Xp = N3.frac (-2863644080760000) (40031365521843049) := by simp only [q11EdgeS000G036082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2863644080760000 : Int) * 40031365521843049 = (-2863644080760000 : Int) * 40031365521843049 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G036082S) = q11EdgeS000G036082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G036082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G036082C = q11EdgeS000G036082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G036082C = N3.frac (39968634478156951) (40031365521843049) := by simp only [q11LiteralS000G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40031365521843049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8006273104368609800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39968634478156951 : Int) * (8006273104368609800 : Int) = (9152817295497941779 : Int) * 200 * 40031365521843049 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G036082C) = N3.frac (9152817295497941779) (8006273104368609800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082Yp = N3.frac (9152817295497941779) (8006273104368609800) := by simp only [q11EdgeS000G036082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8006273104368609800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8006273104368609800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9152817295497941779 : Int) * 8006273104368609800 = (9152817295497941779 : Int) * 8006273104368609800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G036082C) = q11EdgeS000G036082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
