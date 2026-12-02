/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G006.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G006082X : Rat := ((12024885696423143006929 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082Y : Rat := ((222885445810000000 : Rat) / 1009473107292752321)
def q11EdgeS003G006082Xp : Rat := ((-248833594217400000 : Rat) / 1009473107292752321)
def q11EdgeS003G006082Yp : Rat := ((226830658429959718491 : Rat) / 201894621458550464200)
theorem q11EdgeS003G006082X_exact : ellXq q11LiteralS003G006082C = q11EdgeS003G006082X := by
  have hBridge1 : q11LiteralS003G006082C = N3.frac (990526892707247679) (1009473107292752321) := by simp only [q11LiteralS003G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10094731072927523210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (990526892707247679 : Int) * (10094731072927523210000 : Int) = (12661905269476747080657 : Int) * 10000 * 1009473107292752321 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G006082C) = N3.frac (12661905269476747080657) (10094731072927523210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10094731072927523210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5047365536463761605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10094731072927523210000 + (12661905269476747080657 : Int) * 10000) * (5047365536463761605000 : Int) = (12024885696423143006929 : Int) * 10000 * 10094731072927523210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G006082C)) = N3.frac (12024885696423143006929) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G006082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G006082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G006082C = N3.frac (12024885696423143006929) (5047365536463761605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := by simp only [q11EdgeS003G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5047365536463761605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5047365536463761605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12024885696423143006929 : Int) * 5047365536463761605000 = (12024885696423143006929 : Int) * 5047365536463761605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G006082C = q11EdgeS003G006082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G006082Y_exact : ellYq q11LiteralS003G006082S = q11EdgeS003G006082Y := by
  have hBridge1 : q11LiteralS003G006082S = N3.frac (194659778000000000) (1009473107292752321) := by simp only [q11LiteralS003G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (194659778000000000 : Int) * (1009473107292752321 : Int) = (222885445810000000 : Int) * 200 * 1009473107292752321 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G006082S) = N3.frac (222885445810000000) (1009473107292752321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G006082S = (((229 : Rat) / 200) * q11LiteralS003G006082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G006082S = N3.frac (222885445810000000) (1009473107292752321) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := by simp only [q11EdgeS003G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (222885445810000000 : Int) * 1009473107292752321 = (222885445810000000 : Int) * 1009473107292752321 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G006082S = q11EdgeS003G006082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G006082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G006082S = q11EdgeS003G006082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G006082S = N3.frac (194659778000000000) (1009473107292752321) := by simp only [q11LiteralS003G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (194659778000000000 : Int) * (1009473107292752321 : Int) = (-248833594217400000 : Int) * 10000 * 1009473107292752321 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G006082S) = N3.frac (-248833594217400000) (1009473107292752321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G006082Xp = N3.frac (-248833594217400000) (1009473107292752321) := by simp only [q11EdgeS003G006082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-248833594217400000 : Int) * 1009473107292752321 = (-248833594217400000 : Int) * 1009473107292752321 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G006082S) = q11EdgeS003G006082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G006082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G006082C = q11EdgeS003G006082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G006082C = N3.frac (990526892707247679) (1009473107292752321) := by simp only [q11LiteralS003G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201894621458550464200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (990526892707247679 : Int) * (201894621458550464200 : Int) = (226830658429959718491 : Int) * 200 * 1009473107292752321 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G006082C) = N3.frac (226830658429959718491) (201894621458550464200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082Yp = N3.frac (226830658429959718491) (201894621458550464200) := by simp only [q11EdgeS003G006082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201894621458550464200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201894621458550464200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (226830658429959718491 : Int) * 201894621458550464200 = (226830658429959718491 : Int) * 201894621458550464200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G006082C) = q11EdgeS003G006082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
