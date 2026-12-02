/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G024.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G024082X : Rat := ((120271547618461949201 : Rat) / 50322585762570245000)
def q11EdgeS002G024082Y : Rat := ((1839386853000000 : Rat) / 10064517152514049)
def q11EdgeS002G024082Xp : Rat := ((-2053526824620000 : Rat) / 10064517152514049)
def q11EdgeS002G024082Yp : Rat := ((2275225572074282779 : Rat) / 2012903430502809800)
theorem q11EdgeS002G024082X_exact : ellXq q11LiteralS002G024082C = q11EdgeS002G024082X := by
  have hBridge1 : q11LiteralS002G024082C = N3.frac (9935482847485951) (10064517152514049) := by simp only [q11LiteralS002G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (100645171525140490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (9935482847485951 : Int) * (100645171525140490000 : Int) = (127005277239412911633 : Int) * 10000 * 10064517152514049 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G024082C) = N3.frac (127005277239412911633) (100645171525140490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (100645171525140490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (50322585762570245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 100645171525140490000 + (127005277239412911633 : Int) * 10000) * (50322585762570245000 : Int) = (120271547618461949201 : Int) * 10000 * 100645171525140490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G024082C)) = N3.frac (120271547618461949201) (50322585762570245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G024082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G024082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G024082C = N3.frac (120271547618461949201) (50322585762570245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G024082X = N3.frac (120271547618461949201) (50322585762570245000) := by simp only [q11EdgeS002G024082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (50322585762570245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (50322585762570245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (120271547618461949201 : Int) * 50322585762570245000 = (120271547618461949201 : Int) * 50322585762570245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G024082C = q11EdgeS002G024082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G024082Y_exact : ellYq q11LiteralS002G024082S = q11EdgeS002G024082Y := by
  have hBridge1 : q11LiteralS002G024082S = N3.frac (1606451400000000) (10064517152514049) := by simp only [q11LiteralS002G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1606451400000000 : Int) * (10064517152514049 : Int) = (1839386853000000 : Int) * 200 * 10064517152514049 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G024082S) = N3.frac (1839386853000000) (10064517152514049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G024082S = (((229 : Rat) / 200) * q11LiteralS002G024082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G024082S = N3.frac (1839386853000000) (10064517152514049) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G024082Y = N3.frac (1839386853000000) (10064517152514049) := by simp only [q11EdgeS002G024082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1839386853000000 : Int) * 10064517152514049 = (1839386853000000 : Int) * 10064517152514049 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G024082S = q11EdgeS002G024082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G024082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G024082S = q11EdgeS002G024082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G024082S = N3.frac (1606451400000000) (10064517152514049) := by simp only [q11LiteralS002G024082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1606451400000000 : Int) * (10064517152514049 : Int) = (-2053526824620000 : Int) * 10000 * 10064517152514049 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G024082S) = N3.frac (-2053526824620000) (10064517152514049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G024082Xp = N3.frac (-2053526824620000) (10064517152514049) := by simp only [q11EdgeS002G024082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2053526824620000 : Int) * 10064517152514049 = (-2053526824620000 : Int) * 10064517152514049 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G024082S) = q11EdgeS002G024082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G024082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G024082C = q11EdgeS002G024082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G024082C = N3.frac (9935482847485951) (10064517152514049) := by simp only [q11LiteralS002G024082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (10064517152514049 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2012903430502809800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (9935482847485951 : Int) * (2012903430502809800 : Int) = (2275225572074282779 : Int) * 200 * 10064517152514049 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G024082C) = N3.frac (2275225572074282779) (2012903430502809800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G024082Yp = N3.frac (2275225572074282779) (2012903430502809800) := by simp only [q11EdgeS002G024082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (2012903430502809800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2012903430502809800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2275225572074282779 : Int) * 2012903430502809800 = (2275225572074282779 : Int) * 2012903430502809800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G024082C) = q11EdgeS002G024082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
