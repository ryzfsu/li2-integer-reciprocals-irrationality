/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G035.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G035082X : Rat := ((1839004747562630329 : Rat) / 1054187765894605000)
def q11EdgeS004G035082Y : Rat := ((211491203875000 : Rat) / 210837553178921)
def q11EdgeS004G035082Xp : Rat := ((-236112843592500 : Rat) / 210837553178921)
def q11EdgeS004G035082Yp : Rat := ((23280700322027091 : Rat) / 42167510635784200)
theorem q11EdgeS004G035082X_exact : ellXq q11LiteralS004G035082C = q11EdgeS004G035082X := by
  have hBridge1 : q11LiteralS004G035082C = N3.frac (101662446821079) (210837553178921) := by simp only [q11LiteralS004G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2108375531789210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (101662446821079 : Int) * (2108375531789210000 : Int) = (1299551057713852857 : Int) * 10000 * 210837553178921 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G035082C) = N3.frac (1299551057713852857) (2108375531789210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2108375531789210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1054187765894605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2108375531789210000 + (1299551057713852857 : Int) * 10000) * (1054187765894605000 : Int) = (1839004747562630329 : Int) * 10000 * 2108375531789210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G035082C)) = N3.frac (1839004747562630329) (1054187765894605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G035082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G035082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G035082C = N3.frac (1839004747562630329) (1054187765894605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G035082X = N3.frac (1839004747562630329) (1054187765894605000) := by simp only [q11EdgeS004G035082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1054187765894605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1054187765894605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1839004747562630329 : Int) * 1054187765894605000 = (1839004747562630329 : Int) * 1054187765894605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G035082C = q11EdgeS004G035082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G035082Y_exact : ellYq q11LiteralS004G035082S = q11EdgeS004G035082Y := by
  have hBridge1 : q11LiteralS004G035082S = N3.frac (184708475000000) (210837553178921) := by simp only [q11LiteralS004G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (184708475000000 : Int) * (210837553178921 : Int) = (211491203875000 : Int) * 200 * 210837553178921 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G035082S) = N3.frac (211491203875000) (210837553178921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G035082S = (((229 : Rat) / 200) * q11LiteralS004G035082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G035082S = N3.frac (211491203875000) (210837553178921) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G035082Y = N3.frac (211491203875000) (210837553178921) := by simp only [q11EdgeS004G035082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (211491203875000 : Int) * 210837553178921 = (211491203875000 : Int) * 210837553178921 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G035082S = q11EdgeS004G035082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G035082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G035082S = q11EdgeS004G035082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G035082S = N3.frac (184708475000000) (210837553178921) := by simp only [q11LiteralS004G035082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (184708475000000 : Int) * (210837553178921 : Int) = (-236112843592500 : Int) * 10000 * 210837553178921 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G035082S) = N3.frac (-236112843592500) (210837553178921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G035082Xp = N3.frac (-236112843592500) (210837553178921) := by simp only [q11EdgeS004G035082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-236112843592500 : Int) * 210837553178921 = (-236112843592500 : Int) * 210837553178921 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G035082S) = q11EdgeS004G035082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G035082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G035082C = q11EdgeS004G035082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G035082C = N3.frac (101662446821079) (210837553178921) := by simp only [q11LiteralS004G035082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (210837553178921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42167510635784200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (101662446821079 : Int) * (42167510635784200 : Int) = (23280700322027091 : Int) * 200 * 210837553178921 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G035082C) = N3.frac (23280700322027091) (42167510635784200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G035082Yp = N3.frac (23280700322027091) (42167510635784200) := by simp only [q11EdgeS004G035082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (42167510635784200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (42167510635784200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23280700322027091 : Int) * 42167510635784200 = (23280700322027091 : Int) * 42167510635784200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G035082C) = q11EdgeS004G035082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
