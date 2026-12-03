/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G028.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G028082X : Rat := ((187918359131048799481 : Rat) / 78668547729368845000)
def q11EdgeS002G028082Y : Rat := ((2984553278750000 : Rat) / 15733709545873769)
def q11EdgeS002G028082Xp : Rat := ((-3332012625525000 : Rat) / 15733709545873769)
def q11EdgeS002G028082Yp : Rat := ((3553230513994906899 : Rat) / 3146741909174753800)
theorem q11EdgeS002G028082X_exact : ellXq q11LiteralS002G028082C = q11EdgeS002G028082X := by
  have hBridge1 : q11LiteralS002G028082C = N3.frac (15516290454126231) (15733709545873769) := by simp only [q11LiteralS002G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (157337095458737690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15516290454126231 : Int) * (157337095458737690000 : Int) = (198344740875095610873 : Int) * 10000 * 15733709545873769 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G028082C) = N3.frac (198344740875095610873) (157337095458737690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (157337095458737690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78668547729368845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 157337095458737690000 + (198344740875095610873 : Int) * 10000) * (78668547729368845000 : Int) = (187918359131048799481 : Int) * 10000 * 157337095458737690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G028082C)) = N3.frac (187918359131048799481) (78668547729368845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G028082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G028082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G028082C = N3.frac (187918359131048799481) (78668547729368845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G028082X = N3.frac (187918359131048799481) (78668547729368845000) := by simp only [q11EdgeS002G028082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (78668547729368845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78668547729368845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187918359131048799481 : Int) * 78668547729368845000 = (187918359131048799481 : Int) * 78668547729368845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G028082C = q11EdgeS002G028082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G028082Y_exact : ellYq q11LiteralS002G028082S = q11EdgeS002G028082Y := by
  have hBridge1 : q11LiteralS002G028082S = N3.frac (2606596750000000) (15733709545873769) := by simp only [q11LiteralS002G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2606596750000000 : Int) * (15733709545873769 : Int) = (2984553278750000 : Int) * 200 * 15733709545873769 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G028082S) = N3.frac (2984553278750000) (15733709545873769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G028082S = (((229 : Rat) / 200) * q11LiteralS002G028082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G028082S = N3.frac (2984553278750000) (15733709545873769) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G028082Y = N3.frac (2984553278750000) (15733709545873769) := by simp only [q11EdgeS002G028082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2984553278750000 : Int) * 15733709545873769 = (2984553278750000 : Int) * 15733709545873769 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G028082S = q11EdgeS002G028082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G028082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G028082S = q11EdgeS002G028082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G028082S = N3.frac (2606596750000000) (15733709545873769) := by simp only [q11LiteralS002G028082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2606596750000000 : Int) * (15733709545873769 : Int) = (-3332012625525000 : Int) * 10000 * 15733709545873769 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G028082S) = N3.frac (-3332012625525000) (15733709545873769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G028082Xp = N3.frac (-3332012625525000) (15733709545873769) := by simp only [q11EdgeS002G028082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-3332012625525000 : Int) * 15733709545873769 = (-3332012625525000 : Int) * 15733709545873769 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G028082S) = q11EdgeS002G028082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G028082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G028082C = q11EdgeS002G028082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G028082C = N3.frac (15516290454126231) (15733709545873769) := by simp only [q11LiteralS002G028082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15733709545873769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3146741909174753800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15516290454126231 : Int) * (3146741909174753800 : Int) = (3553230513994906899 : Int) * 200 * 15733709545873769 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G028082C) = N3.frac (3553230513994906899) (3146741909174753800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G028082Yp = N3.frac (3553230513994906899) (3146741909174753800) := by simp only [q11EdgeS002G028082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3146741909174753800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3146741909174753800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3553230513994906899 : Int) * 3146741909174753800 = (3553230513994906899 : Int) * 3146741909174753800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G028082C) = q11EdgeS002G028082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
