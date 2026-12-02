/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G028.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G028082X : Rat := ((775455904310786825089 : Rat) / 16113808892737770805000)
def q11EdgeS005G028082Y : Rat := ((1974174513745000000 : Rat) / 3222761778547554161)
def q11EdgeS005G028082Xp : Rat := ((-2204006358882300000 : Rat) / 3222761778547554161)
def q11EdgeS005G028082Yp : Rat := ((-623512447287389902869 : Rat) / 644552355709510832200)
theorem q11EdgeS005G028082X_exact : ellXq q11LiteralS005G028082C = q11EdgeS005G028082X := by
  have hBridge1 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (32227617785475541610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-2722761778547554161 : Int) * (32227617785475541610000 : Int) = (-34805063815173384840063 : Int) * 10000 * 3222761778547554161 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G028082C) = N3.frac (-34805063815173384840063) (32227617785475541610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (32227617785475541610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 32227617785475541610000 + (-34805063815173384840063 : Int) * 10000) * (16113808892737770805000 : Int) = (775455904310786825089 : Int) * 10000 * 32227617785475541610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G028082C)) = N3.frac (775455904310786825089) (16113808892737770805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G028082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G028082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G028082C = N3.frac (775455904310786825089) (16113808892737770805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G028082X = N3.frac (775455904310786825089) (16113808892737770805000) := by simp only [q11EdgeS005G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (16113808892737770805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (775455904310786825089 : Int) * 16113808892737770805000 = (775455904310786825089 : Int) * 16113808892737770805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G028082C = q11EdgeS005G028082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G028082Y_exact : ellYq q11LiteralS005G028082S = q11EdgeS005G028082Y := by
  have hBridge1 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1724169881000000000 : Int) * (3222761778547554161 : Int) = (1974174513745000000 : Int) * 200 * 3222761778547554161 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G028082S) = N3.frac (1974174513745000000) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G028082S = (((229 : Rat) / 200) * q11LiteralS005G028082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G028082S = N3.frac (1974174513745000000) (3222761778547554161) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G028082Y = N3.frac (1974174513745000000) (3222761778547554161) := by simp only [q11EdgeS005G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1974174513745000000 : Int) * 3222761778547554161 = (1974174513745000000 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G028082S = q11EdgeS005G028082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G028082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G028082S = q11EdgeS005G028082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G028082S = N3.frac (1724169881000000000) (3222761778547554161) := by simp only [q11LiteralS005G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1724169881000000000 : Int) * (3222761778547554161 : Int) = (-2204006358882300000 : Int) * 10000 * 3222761778547554161 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G028082S) = N3.frac (-2204006358882300000) (3222761778547554161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G028082Xp = N3.frac (-2204006358882300000) (3222761778547554161) := by simp only [q11EdgeS005G028082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2204006358882300000 : Int) * 3222761778547554161 = (-2204006358882300000 : Int) * 3222761778547554161 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G028082S) = q11EdgeS005G028082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G028082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G028082C = q11EdgeS005G028082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G028082C = N3.frac (-2722761778547554161) (3222761778547554161) := by simp only [q11LiteralS005G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3222761778547554161 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-2722761778547554161 : Int) * (644552355709510832200 : Int) = (-623512447287389902869 : Int) * 200 * 3222761778547554161 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G028082C) = N3.frac (-623512447287389902869) (644552355709510832200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G028082Yp = N3.frac (-623512447287389902869) (644552355709510832200) := by simp only [q11EdgeS005G028082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (644552355709510832200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-623512447287389902869 : Int) * 644552355709510832200 = (-623512447287389902869 : Int) * 644552355709510832200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G028082C) = q11EdgeS005G028082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
