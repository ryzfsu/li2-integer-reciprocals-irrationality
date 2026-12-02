/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G030.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G030082X : Rat := ((481191995448294169561 : Rat) / 200585915790318445000)
def q11EdgeS001G030082Y : Rat := ((4957903586000000 : Rat) / 40117183158063689)
def q11EdgeS001G030082Xp : Rat := ((-5535098824440000 : Rat) / 40117183158063689)
def q11EdgeS001G030082Yp : Rat := ((9133165056803415219 : Rat) / 8023436631612737800)
theorem q11EdgeS001G030082X_exact : ellXq q11LiteralS001G030082C = q11EdgeS001G030082X := by
  have hBridge1 : q11LiteralS001G030082C = N3.frac (39882816841936311) (40117183158063689) := by simp only [q11LiteralS001G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (401171831580636890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (39882816841936311 : Int) * (401171831580636890000 : Int) = (509822047690471863513 : Int) * 10000 * 40117183158063689 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G030082C) = N3.frac (509822047690471863513) (401171831580636890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (401171831580636890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (200585915790318445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 401171831580636890000 + (509822047690471863513 : Int) * 10000) * (200585915790318445000 : Int) = (481191995448294169561 : Int) * 10000 * 401171831580636890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G030082C)) = N3.frac (481191995448294169561) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G030082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G030082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G030082C = N3.frac (481191995448294169561) (200585915790318445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := by simp only [q11EdgeS001G030082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (200585915790318445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (200585915790318445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (481191995448294169561 : Int) * 200585915790318445000 = (481191995448294169561 : Int) * 200585915790318445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G030082C = q11EdgeS001G030082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G030082Y_exact : ellYq q11LiteralS001G030082S = q11EdgeS001G030082Y := by
  have hBridge1 : q11LiteralS001G030082S = N3.frac (4330046800000000) (40117183158063689) := by simp only [q11LiteralS001G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4330046800000000 : Int) * (40117183158063689 : Int) = (4957903586000000 : Int) * 200 * 40117183158063689 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G030082S) = N3.frac (4957903586000000) (40117183158063689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G030082S = (((229 : Rat) / 200) * q11LiteralS001G030082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G030082S = N3.frac (4957903586000000) (40117183158063689) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := by simp only [q11EdgeS001G030082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4957903586000000 : Int) * 40117183158063689 = (4957903586000000 : Int) * 40117183158063689 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G030082S = q11EdgeS001G030082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G030082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G030082S = q11EdgeS001G030082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G030082S = N3.frac (4330046800000000) (40117183158063689) := by simp only [q11LiteralS001G030082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4330046800000000 : Int) * (40117183158063689 : Int) = (-5535098824440000 : Int) * 10000 * 40117183158063689 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G030082S) = N3.frac (-5535098824440000) (40117183158063689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G030082Xp = N3.frac (-5535098824440000) (40117183158063689) := by simp only [q11EdgeS001G030082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5535098824440000 : Int) * 40117183158063689 = (-5535098824440000 : Int) * 40117183158063689 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G030082S) = q11EdgeS001G030082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G030082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G030082C = q11EdgeS001G030082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G030082C = N3.frac (39882816841936311) (40117183158063689) := by simp only [q11LiteralS001G030082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (40117183158063689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8023436631612737800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (39882816841936311 : Int) * (8023436631612737800 : Int) = (9133165056803415219 : Int) * 200 * 40117183158063689 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G030082C) = N3.frac (9133165056803415219) (8023436631612737800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082Yp = N3.frac (9133165056803415219) (8023436631612737800) := by simp only [q11EdgeS001G030082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8023436631612737800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8023436631612737800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9133165056803415219 : Int) * 8023436631612737800 = (9133165056803415219 : Int) * 8023436631612737800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G030082C) = q11EdgeS001G030082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
