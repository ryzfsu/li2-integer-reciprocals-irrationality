/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G011.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G011082X : Rat := ((187942015806045377561 : Rat) / 78511046564278445000)
def q11EdgeS002G011082Y : Rat := ((2515245258750000 : Rat) / 15702209312855689)
def q11EdgeS002G011082Xp : Rat := ((-2808068134725000 : Rat) / 15702209312855689)
def q11EdgeS002G011082Yp : Rat := ((3560444067356047219 : Rat) / 3140441862571137800)
theorem q11EdgeS002G011082X_exact : ellXq q11LiteralS002G011082C = q11EdgeS002G011082X := by
  have hBridge1 : q11LiteralS002G011082C = N3.frac (15547790687144311) (15702209312855689) := by simp only [q11LiteralS002G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (157022093128556890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (15547790687144311 : Int) * (157022093128556890000 : Int) = (198747408353765727513 : Int) * 10000 * 15702209312855689 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G011082C) = N3.frac (198747408353765727513) (157022093128556890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (157022093128556890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78511046564278445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 157022093128556890000 + (198747408353765727513 : Int) * 10000) * (78511046564278445000 : Int) = (187942015806045377561 : Int) * 10000 * 157022093128556890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G011082C)) = N3.frac (187942015806045377561) (78511046564278445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G011082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G011082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G011082C = N3.frac (187942015806045377561) (78511046564278445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G011082X = N3.frac (187942015806045377561) (78511046564278445000) := by simp only [q11EdgeS002G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (78511046564278445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (78511046564278445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (187942015806045377561 : Int) * 78511046564278445000 = (187942015806045377561 : Int) * 78511046564278445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G011082C = q11EdgeS002G011082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G011082Y_exact : ellYq q11LiteralS002G011082S = q11EdgeS002G011082Y := by
  have hBridge1 : q11LiteralS002G011082S = N3.frac (2196720750000000) (15702209312855689) := by simp only [q11LiteralS002G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2196720750000000 : Int) * (15702209312855689 : Int) = (2515245258750000 : Int) * 200 * 15702209312855689 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G011082S) = N3.frac (2515245258750000) (15702209312855689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G011082S = (((229 : Rat) / 200) * q11LiteralS002G011082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G011082S = N3.frac (2515245258750000) (15702209312855689) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G011082Y = N3.frac (2515245258750000) (15702209312855689) := by simp only [q11EdgeS002G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2515245258750000 : Int) * 15702209312855689 = (2515245258750000 : Int) * 15702209312855689 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G011082S = q11EdgeS002G011082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G011082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G011082S = q11EdgeS002G011082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G011082S = N3.frac (2196720750000000) (15702209312855689) := by simp only [q11LiteralS002G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (2196720750000000 : Int) * (15702209312855689 : Int) = (-2808068134725000 : Int) * 10000 * 15702209312855689 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G011082S) = N3.frac (-2808068134725000) (15702209312855689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G011082Xp = N3.frac (-2808068134725000) (15702209312855689) := by simp only [q11EdgeS002G011082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-2808068134725000 : Int) * 15702209312855689 = (-2808068134725000 : Int) * 15702209312855689 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G011082S) = q11EdgeS002G011082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G011082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G011082C = q11EdgeS002G011082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G011082C = N3.frac (15547790687144311) (15702209312855689) := by simp only [q11LiteralS002G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (15702209312855689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3140441862571137800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (15547790687144311 : Int) * (3140441862571137800 : Int) = (3560444067356047219 : Int) * 200 * 15702209312855689 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G011082C) = N3.frac (3560444067356047219) (3140441862571137800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G011082Yp = N3.frac (3560444067356047219) (3140441862571137800) := by simp only [q11EdgeS002G011082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (3140441862571137800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3140441862571137800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3560444067356047219 : Int) * 3140441862571137800 = (3560444067356047219 : Int) * 3140441862571137800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G011082C) = q11EdgeS002G011082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
