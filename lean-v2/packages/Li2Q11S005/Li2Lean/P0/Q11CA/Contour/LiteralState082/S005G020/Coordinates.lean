/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G020.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G020082X : Rat := ((9242148974435256772601 : Rat) / 23574241182188703245000)
def q11EdgeS005G020082Y : Rat := ((4413732619530000000 : Rat) / 4714848236437740649)
def q11EdgeS005G020082Xp : Rat := ((-4927575901786200000 : Rat) / 4714848236437740649)
def q11EdgeS005G020082Yp : Rat := ((-621700246144242608621 : Rat) / 942969647287548129800)
theorem q11EdgeS005G020082X_exact : ellXq q11LiteralS005G020082C = q11EdgeS005G020082X := by
  have hBridge1 : q11LiteralS005G020082C = N3.frac (-2714848236437740649) (4714848236437740649) := by simp only [q11LiteralS005G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (47148482364377406490000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-2714848236437740649 : Int) * (47148482364377406490000 : Int) = (-34703905006383638716167 : Int) * 10000 * 4714848236437740649 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G020082C) = N3.frac (-34703905006383638716167) (47148482364377406490000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (47148482364377406490000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 47148482364377406490000 + (-34703905006383638716167 : Int) * 10000) * (23574241182188703245000 : Int) = (9242148974435256772601 : Int) * 10000 * 47148482364377406490000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G020082C)) = N3.frac (9242148974435256772601) (23574241182188703245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G020082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G020082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G020082C = N3.frac (9242148974435256772601) (23574241182188703245000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G020082X = N3.frac (9242148974435256772601) (23574241182188703245000) := by simp only [q11EdgeS005G020082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23574241182188703245000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (9242148974435256772601 : Int) * 23574241182188703245000 = (9242148974435256772601 : Int) * 23574241182188703245000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G020082C = q11EdgeS005G020082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G020082Y_exact : ellYq q11LiteralS005G020082S = q11EdgeS005G020082Y := by
  have hBridge1 : q11LiteralS005G020082S = N3.frac (3854788314000000000) (4714848236437740649) := by simp only [q11LiteralS005G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3854788314000000000 : Int) * (4714848236437740649 : Int) = (4413732619530000000 : Int) * 200 * 4714848236437740649 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G020082S) = N3.frac (4413732619530000000) (4714848236437740649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G020082S = (((229 : Rat) / 200) * q11LiteralS005G020082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G020082S = N3.frac (4413732619530000000) (4714848236437740649) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G020082Y = N3.frac (4413732619530000000) (4714848236437740649) := by simp only [q11EdgeS005G020082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4413732619530000000 : Int) * 4714848236437740649 = (4413732619530000000 : Int) * 4714848236437740649 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G020082S = q11EdgeS005G020082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G020082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G020082S = q11EdgeS005G020082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G020082S = N3.frac (3854788314000000000) (4714848236437740649) := by simp only [q11LiteralS005G020082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (3854788314000000000 : Int) * (4714848236437740649 : Int) = (-4927575901786200000 : Int) * 10000 * 4714848236437740649 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G020082S) = N3.frac (-4927575901786200000) (4714848236437740649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G020082Xp = N3.frac (-4927575901786200000) (4714848236437740649) := by simp only [q11EdgeS005G020082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-4927575901786200000 : Int) * 4714848236437740649 = (-4927575901786200000 : Int) * 4714848236437740649 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G020082S) = q11EdgeS005G020082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G020082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G020082C = q11EdgeS005G020082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G020082C = N3.frac (-2714848236437740649) (4714848236437740649) := by simp only [q11LiteralS005G020082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4714848236437740649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-2714848236437740649 : Int) * (942969647287548129800 : Int) = (-621700246144242608621 : Int) * 200 * 4714848236437740649 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G020082C) = N3.frac (-621700246144242608621) (942969647287548129800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G020082Yp = N3.frac (-621700246144242608621) (942969647287548129800) := by simp only [q11EdgeS005G020082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (942969647287548129800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-621700246144242608621 : Int) * 942969647287548129800 = (-621700246144242608621 : Int) * 942969647287548129800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G020082C) = q11EdgeS005G020082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
