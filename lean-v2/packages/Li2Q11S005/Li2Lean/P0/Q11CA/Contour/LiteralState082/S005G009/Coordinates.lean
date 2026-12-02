/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G009.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G009082X : Rat := ((174402064654156015361 : Rat) / 168657192715339445000)
def q11EdgeS005G009082Y : Rat := ((38517847803750000 : Rat) / 33731438543067889)
def q11EdgeS005G009082Xp : Rat := ((-43002065369025000 : Rat) / 33731438543067889)
def q11EdgeS005G009082Yp : Rat := ((-568249426362546581 : Rat) / 6746287708613577800)
theorem q11EdgeS005G009082X_exact : ellXq q11LiteralS005G009082C = q11EdgeS005G009082X := by
  have hBridge1 : q11LiteralS005G009082C = N3.frac (-2481438543067889) (33731438543067889) := by simp only [q11LiteralS005G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (337314385430678890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-2481438543067889 : Int) * (337314385430678890000 : Int) = (-31720228896036825087 : Int) * 10000 * 33731438543067889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G009082C) = N3.frac (-31720228896036825087) (337314385430678890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (337314385430678890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 337314385430678890000 + (-31720228896036825087 : Int) * 10000) * (168657192715339445000 : Int) = (174402064654156015361 : Int) * 10000 * 337314385430678890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G009082C)) = N3.frac (174402064654156015361) (168657192715339445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G009082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G009082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G009082C = N3.frac (174402064654156015361) (168657192715339445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (174402064654156015361 : Int) * 168657192715339445000 = (174402064654156015361 : Int) * 168657192715339445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G009082C = q11EdgeS005G009082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G009082Y_exact : ellYq q11LiteralS005G009082S = q11EdgeS005G009082Y := by
  have hBridge1 : q11LiteralS005G009082S = N3.frac (33640041750000000) (33731438543067889) := by simp only [q11LiteralS005G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (33640041750000000 : Int) * (33731438543067889 : Int) = (38517847803750000 : Int) * 200 * 33731438543067889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G009082S) = N3.frac (38517847803750000) (33731438543067889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G009082S = (((229 : Rat) / 200) * q11LiteralS005G009082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G009082S = N3.frac (38517847803750000) (33731438543067889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * 33731438543067889 = (38517847803750000 : Int) * 33731438543067889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G009082S = q11EdgeS005G009082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G009082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G009082S = q11EdgeS005G009082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G009082S = N3.frac (33640041750000000) (33731438543067889) := by simp only [q11LiteralS005G009082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (33640041750000000 : Int) * (33731438543067889 : Int) = (-43002065369025000 : Int) * 10000 * 33731438543067889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G009082S) = N3.frac (-43002065369025000) (33731438543067889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G009082Xp = N3.frac (-43002065369025000) (33731438543067889) := by simp only [q11EdgeS005G009082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-43002065369025000 : Int) * 33731438543067889 = (-43002065369025000 : Int) * 33731438543067889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G009082S) = q11EdgeS005G009082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G009082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G009082C = q11EdgeS005G009082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G009082C = N3.frac (-2481438543067889) (33731438543067889) := by simp only [q11LiteralS005G009082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-2481438543067889 : Int) * (6746287708613577800 : Int) = (-568249426362546581 : Int) * 200 * 33731438543067889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G009082C) = N3.frac (-568249426362546581) (6746287708613577800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082Yp = N3.frac (-568249426362546581) (6746287708613577800) := by simp only [q11EdgeS005G009082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6746287708613577800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-568249426362546581 : Int) * 6746287708613577800 = (-568249426362546581 : Int) * 6746287708613577800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G009082C) = q11EdgeS005G009082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
