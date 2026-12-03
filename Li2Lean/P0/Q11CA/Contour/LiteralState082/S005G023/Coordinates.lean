/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G023.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G023082X : Rat := ((7945009162782040192841 : Rat) / 32210325147922502045000)
def q11EdgeS005G023082Y : Rat := ((5342165592870000000 : Rat) / 6442065029584500409)
def q11EdgeS005G023082Xp : Rat := ((-5964096312109800000 : Rat) / 6442065029584500409)
def q11EdgeS005G023082Yp : Rat := ((-1017232891774850593661 : Rat) / 1288413005916900081800)
theorem q11EdgeS005G023082X_exact : ellXq q11LiteralS005G023082C = q11EdgeS005G023082X := by
  have hBridge1 : q11LiteralS005G023082C = N3.frac (-4442065029584500409) (6442065029584500409) := by simp only [q11LiteralS005G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (64420650295845004090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-4442065029584500409 : Int) * (64420650295845004090000 : Int) = (-56782917273178668728247 : Int) * 10000 * 6442065029584500409 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G023082C) = N3.frac (-56782917273178668728247) (64420650295845004090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (64420650295845004090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 64420650295845004090000 + (-56782917273178668728247 : Int) * 10000) * (32210325147922502045000 : Int) = (7945009162782040192841 : Int) * 10000 * 64420650295845004090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G023082C)) = N3.frac (7945009162782040192841) (32210325147922502045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G023082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G023082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G023082C = N3.frac (7945009162782040192841) (32210325147922502045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G023082X = N3.frac (7945009162782040192841) (32210325147922502045000) := by simp only [q11EdgeS005G023082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32210325147922502045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7945009162782040192841 : Int) * 32210325147922502045000 = (7945009162782040192841 : Int) * 32210325147922502045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G023082C = q11EdgeS005G023082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G023082Y_exact : ellYq q11LiteralS005G023082S = q11EdgeS005G023082Y := by
  have hBridge1 : q11LiteralS005G023082S = N3.frac (4665646806000000000) (6442065029584500409) := by simp only [q11LiteralS005G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4665646806000000000 : Int) * (6442065029584500409 : Int) = (5342165592870000000 : Int) * 200 * 6442065029584500409 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G023082S) = N3.frac (5342165592870000000) (6442065029584500409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G023082S = (((229 : Rat) / 200) * q11LiteralS005G023082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G023082S = N3.frac (5342165592870000000) (6442065029584500409) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G023082Y = N3.frac (5342165592870000000) (6442065029584500409) := by simp only [q11EdgeS005G023082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5342165592870000000 : Int) * 6442065029584500409 = (5342165592870000000 : Int) * 6442065029584500409 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G023082S = q11EdgeS005G023082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G023082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G023082S = q11EdgeS005G023082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G023082S = N3.frac (4665646806000000000) (6442065029584500409) := by simp only [q11LiteralS005G023082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4665646806000000000 : Int) * (6442065029584500409 : Int) = (-5964096312109800000 : Int) * 10000 * 6442065029584500409 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G023082S) = N3.frac (-5964096312109800000) (6442065029584500409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G023082Xp = N3.frac (-5964096312109800000) (6442065029584500409) := by simp only [q11EdgeS005G023082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5964096312109800000 : Int) * 6442065029584500409 = (-5964096312109800000 : Int) * 6442065029584500409 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G023082S) = q11EdgeS005G023082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G023082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G023082C = q11EdgeS005G023082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G023082C = N3.frac (-4442065029584500409) (6442065029584500409) := by simp only [q11LiteralS005G023082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6442065029584500409 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-4442065029584500409 : Int) * (1288413005916900081800 : Int) = (-1017232891774850593661 : Int) * 200 * 6442065029584500409 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G023082C) = N3.frac (-1017232891774850593661) (1288413005916900081800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G023082Yp = N3.frac (-1017232891774850593661) (1288413005916900081800) := by simp only [q11EdgeS005G023082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1288413005916900081800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1017232891774850593661 : Int) * 1288413005916900081800 = (-1017232891774850593661 : Int) * 1288413005916900081800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G023082C) = q11EdgeS005G023082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
