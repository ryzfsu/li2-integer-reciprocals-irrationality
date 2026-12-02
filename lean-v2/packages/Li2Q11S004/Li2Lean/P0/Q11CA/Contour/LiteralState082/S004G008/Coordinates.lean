/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G008.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G008082X : Rat := ((186896206672993984129 : Rat) / 85473823748375605000)
def q11EdgeS004G008082Y : Rat := ((10974112523750000 : Rat) / 17094764749675121)
def q11EdgeS004G008082Xp : Rat := ((-12251710077825000 : Rat) / 17094764749675121)
def q11EdgeS004G008082Yp : Rat := ((3241548872324397291 : Rat) / 3418952949935024200)
theorem q11EdgeS004G008082X_exact : ellXq q11LiteralS004G008082C = q11EdgeS004G008082X := by
  have hBridge1 : q11LiteralS004G008082C = N3.frac (14155235250324879) (17094764749675121) := by simp only [q11LiteralS004G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170947647496751210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (14155235250324879 : Int) * (170947647496751210000 : Int) = (180946372204902928257 : Int) * 10000 * 17094764749675121 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G008082C) = N3.frac (180946372204902928257) (170947647496751210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (170947647496751210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (85473823748375605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 170947647496751210000 + (180946372204902928257 : Int) * 10000) * (85473823748375605000 : Int) = (186896206672993984129 : Int) * 10000 * 170947647496751210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G008082C)) = N3.frac (186896206672993984129) (85473823748375605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G008082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G008082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G008082C = N3.frac (186896206672993984129) (85473823748375605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G008082X = N3.frac (186896206672993984129) (85473823748375605000) := by simp only [q11EdgeS004G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (85473823748375605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (85473823748375605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (186896206672993984129 : Int) * 85473823748375605000 = (186896206672993984129 : Int) * 85473823748375605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G008082C = q11EdgeS004G008082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G008082Y_exact : ellYq q11LiteralS004G008082S = q11EdgeS004G008082Y := by
  have hBridge1 : q11LiteralS004G008082S = N3.frac (9584377750000000) (17094764749675121) := by simp only [q11LiteralS004G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (9584377750000000 : Int) * (17094764749675121 : Int) = (10974112523750000 : Int) * 200 * 17094764749675121 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G008082S) = N3.frac (10974112523750000) (17094764749675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G008082S = (((229 : Rat) / 200) * q11LiteralS004G008082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G008082S = N3.frac (10974112523750000) (17094764749675121) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G008082Y = N3.frac (10974112523750000) (17094764749675121) := by simp only [q11EdgeS004G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10974112523750000 : Int) * 17094764749675121 = (10974112523750000 : Int) * 17094764749675121 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G008082S = q11EdgeS004G008082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G008082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G008082S = q11EdgeS004G008082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G008082S = N3.frac (9584377750000000) (17094764749675121) := by simp only [q11LiteralS004G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (9584377750000000 : Int) * (17094764749675121 : Int) = (-12251710077825000 : Int) * 10000 * 17094764749675121 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G008082S) = N3.frac (-12251710077825000) (17094764749675121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G008082Xp = N3.frac (-12251710077825000) (17094764749675121) := by simp only [q11EdgeS004G008082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-12251710077825000 : Int) * 17094764749675121 = (-12251710077825000 : Int) * 17094764749675121 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G008082S) = q11EdgeS004G008082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G008082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G008082C = q11EdgeS004G008082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G008082C = N3.frac (14155235250324879) (17094764749675121) := by simp only [q11LiteralS004G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (17094764749675121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3418952949935024200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (14155235250324879 : Int) * (3418952949935024200 : Int) = (3241548872324397291 : Int) * 200 * 17094764749675121 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G008082C) = N3.frac (3241548872324397291) (3418952949935024200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G008082Yp = N3.frac (3241548872324397291) (3418952949935024200) := by simp only [q11EdgeS004G008082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3418952949935024200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3418952949935024200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3241548872324397291 : Int) * 3418952949935024200 = (3241548872324397291 : Int) * 3418952949935024200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G008082C) = q11EdgeS004G008082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
