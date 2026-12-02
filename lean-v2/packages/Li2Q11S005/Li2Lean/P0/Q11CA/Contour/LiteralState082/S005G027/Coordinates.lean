/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G027.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G027082X : Rat := ((1137259111712085195361 : Rat) / 13704999256244439445000)
def q11EdgeS005G027082Y : Rat := ((1807142241215000000 : Rat) / 2740999851248887889)
def q11EdgeS005G027082Xp : Rat := ((-2017528320476100000 : Rat) / 2740999851248887889)
def q11EdgeS005G027082Yp : Rat := ((-513188965935995326581 : Rat) / 548199970249777577800)
theorem q11EdgeS005G027082X_exact : ellXq q11LiteralS005G027082C = q11EdgeS005G027082X := by
  have hBridge1 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (27409998512488878890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-2240999851248887889 : Int) * (27409998512488878890000 : Int) = (-28646701098514533885087 : Int) * 10000 * 2740999851248887889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G027082C) = N3.frac (-28646701098514533885087) (27409998512488878890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27409998512488878890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 27409998512488878890000 + (-28646701098514533885087 : Int) * 10000) * (13704999256244439445000 : Int) = (1137259111712085195361 : Int) * 10000 * 27409998512488878890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G027082C)) = N3.frac (1137259111712085195361) (13704999256244439445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G027082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G027082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G027082C = N3.frac (1137259111712085195361) (13704999256244439445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G027082X = N3.frac (1137259111712085195361) (13704999256244439445000) := by simp only [q11EdgeS005G027082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13704999256244439445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1137259111712085195361 : Int) * 13704999256244439445000 = (1137259111712085195361 : Int) * 13704999256244439445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G027082C = q11EdgeS005G027082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G027082Y_exact : ellYq q11LiteralS005G027082S = q11EdgeS005G027082Y := by
  have hBridge1 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1578290167000000000 : Int) * (2740999851248887889 : Int) = (1807142241215000000 : Int) * 200 * 2740999851248887889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G027082S) = N3.frac (1807142241215000000) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G027082S = (((229 : Rat) / 200) * q11LiteralS005G027082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G027082S = N3.frac (1807142241215000000) (2740999851248887889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G027082Y = N3.frac (1807142241215000000) (2740999851248887889) := by simp only [q11EdgeS005G027082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1807142241215000000 : Int) * 2740999851248887889 = (1807142241215000000 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G027082S = q11EdgeS005G027082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G027082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G027082S = q11EdgeS005G027082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G027082S = N3.frac (1578290167000000000) (2740999851248887889) := by simp only [q11LiteralS005G027082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1578290167000000000 : Int) * (2740999851248887889 : Int) = (-2017528320476100000 : Int) * 10000 * 2740999851248887889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G027082S) = N3.frac (-2017528320476100000) (2740999851248887889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G027082Xp = N3.frac (-2017528320476100000) (2740999851248887889) := by simp only [q11EdgeS005G027082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2017528320476100000 : Int) * 2740999851248887889 = (-2017528320476100000 : Int) * 2740999851248887889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G027082S) = q11EdgeS005G027082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G027082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G027082C = q11EdgeS005G027082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G027082C = N3.frac (-2240999851248887889) (2740999851248887889) := by simp only [q11LiteralS005G027082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2740999851248887889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-2240999851248887889 : Int) * (548199970249777577800 : Int) = (-513188965935995326581 : Int) * 200 * 2740999851248887889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G027082C) = N3.frac (-513188965935995326581) (548199970249777577800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G027082Yp = N3.frac (-513188965935995326581) (548199970249777577800) := by simp only [q11EdgeS005G027082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (548199970249777577800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-513188965935995326581 : Int) * 548199970249777577800 = (-513188965935995326581 : Int) * 548199970249777577800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G027082C) = q11EdgeS005G027082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
