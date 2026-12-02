/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G025.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G025082X : Rat := ((6596613148117452733081 : Rat) / 41187662129710700845000)
def q11EdgeS005G025082Y : Rat := ((6160709682730000000 : Rat) / 8237532425942140169)
def q11EdgeS005G025082Xp : Rat := ((-6877934661514200000 : Rat) / 8237532425942140169)
def q11EdgeS005G025082Yp : Rat := ((-1428394925540750098701 : Rat) / 1647506485188428033800)
theorem q11EdgeS005G025082X_exact : ellXq q11LiteralS005G025082C = q11EdgeS005G025082X := by
  have hBridge1 : q11LiteralS005G025082C = N3.frac (-6237532425942140169) (8237532425942140169) := by simp only [q11LiteralS005G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (82375324259421401690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-6237532425942140169 : Int) * (82375324259421401690000 : Int) = (-79734377000818377780327 : Int) * 10000 * 8237532425942140169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G025082C) = N3.frac (-79734377000818377780327) (82375324259421401690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (82375324259421401690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 82375324259421401690000 + (-79734377000818377780327 : Int) * 10000) * (41187662129710700845000 : Int) = (6596613148117452733081 : Int) * 10000 * 82375324259421401690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G025082C)) = N3.frac (6596613148117452733081) (41187662129710700845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G025082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G025082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G025082C = N3.frac (6596613148117452733081) (41187662129710700845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G025082X = N3.frac (6596613148117452733081) (41187662129710700845000) := by simp only [q11EdgeS005G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41187662129710700845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6596613148117452733081 : Int) * 41187662129710700845000 = (6596613148117452733081 : Int) * 41187662129710700845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G025082C = q11EdgeS005G025082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G025082Y_exact : ellYq q11LiteralS005G025082S = q11EdgeS005G025082Y := by
  have hBridge1 : q11LiteralS005G025082S = N3.frac (5380532474000000000) (8237532425942140169) := by simp only [q11LiteralS005G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (5380532474000000000 : Int) * (8237532425942140169 : Int) = (6160709682730000000 : Int) * 200 * 8237532425942140169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G025082S) = N3.frac (6160709682730000000) (8237532425942140169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G025082S = (((229 : Rat) / 200) * q11LiteralS005G025082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G025082S = N3.frac (6160709682730000000) (8237532425942140169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G025082Y = N3.frac (6160709682730000000) (8237532425942140169) := by simp only [q11EdgeS005G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6160709682730000000 : Int) * 8237532425942140169 = (6160709682730000000 : Int) * 8237532425942140169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G025082S = q11EdgeS005G025082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G025082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G025082S = q11EdgeS005G025082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G025082S = N3.frac (5380532474000000000) (8237532425942140169) := by simp only [q11LiteralS005G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (5380532474000000000 : Int) * (8237532425942140169 : Int) = (-6877934661514200000 : Int) * 10000 * 8237532425942140169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G025082S) = N3.frac (-6877934661514200000) (8237532425942140169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G025082Xp = N3.frac (-6877934661514200000) (8237532425942140169) := by simp only [q11EdgeS005G025082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6877934661514200000 : Int) * 8237532425942140169 = (-6877934661514200000 : Int) * 8237532425942140169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G025082S) = q11EdgeS005G025082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G025082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G025082C = q11EdgeS005G025082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G025082C = N3.frac (-6237532425942140169) (8237532425942140169) := by simp only [q11LiteralS005G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (8237532425942140169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-6237532425942140169 : Int) * (1647506485188428033800 : Int) = (-1428394925540750098701 : Int) * 200 * 8237532425942140169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G025082C) = N3.frac (-1428394925540750098701) (1647506485188428033800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G025082Yp = N3.frac (-1428394925540750098701) (1647506485188428033800) := by simp only [q11EdgeS005G025082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1647506485188428033800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1428394925540750098701 : Int) * 1647506485188428033800 = (-1428394925540750098701 : Int) * 1647506485188428033800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G025082C) = q11EdgeS005G025082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
