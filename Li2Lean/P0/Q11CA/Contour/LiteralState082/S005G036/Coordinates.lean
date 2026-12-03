/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G036.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G036082X : Rat := ((-89238703287522527088071 : Rat) / 679239036534770486605000)
def q11EdgeS005G036082Y : Rat := ((26592393391690000000 : Rat) / 135847807306954097321)
def q11EdgeS005G036082Xp : Rat := ((-29688258928032600000 : Rat) / 135847807306954097321)
def q11EdgeS005G036082Yp : Rat := ((-30651147873292488286509 : Rat) / 27169561461390819464200)
theorem q11EdgeS005G036082X_exact : ellXq q11LiteralS005G036082C = q11EdgeS005G036082X := by
  have hBridge1 : q11LiteralS005G036082C = N3.frac (-133847807306954097321) (135847807306954097321) := by simp only [q11LiteralS005G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1358478073069540973210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-133847807306954097321 : Int) * (1358478073069540973210000 : Int) = (-1710976520804794226054343 : Int) * 10000 * 135847807306954097321 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G036082C) = N3.frac (-1710976520804794226054343) (1358478073069540973210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1358478073069540973210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 1358478073069540973210000 + (-1710976520804794226054343 : Int) * 10000) * (679239036534770486605000 : Int) = (-89238703287522527088071 : Int) * 10000 * 1358478073069540973210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G036082C)) = N3.frac (-89238703287522527088071) (679239036534770486605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G036082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G036082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G036082C = N3.frac (-89238703287522527088071) (679239036534770486605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G036082X = N3.frac (-89238703287522527088071) (679239036534770486605000) := by simp only [q11EdgeS005G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (679239036534770486605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-89238703287522527088071 : Int) * 679239036534770486605000 = (-89238703287522527088071 : Int) * 679239036534770486605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G036082C = q11EdgeS005G036082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G036082Y_exact : ellYq q11LiteralS005G036082S = q11EdgeS005G036082Y := by
  have hBridge1 : q11LiteralS005G036082S = N3.frac (23224797722000000000) (135847807306954097321) := by simp only [q11LiteralS005G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (23224797722000000000 : Int) * (135847807306954097321 : Int) = (26592393391690000000 : Int) * 200 * 135847807306954097321 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G036082S) = N3.frac (26592393391690000000) (135847807306954097321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G036082S = (((229 : Rat) / 200) * q11LiteralS005G036082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G036082S = N3.frac (26592393391690000000) (135847807306954097321) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G036082Y = N3.frac (26592393391690000000) (135847807306954097321) := by simp only [q11EdgeS005G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (26592393391690000000 : Int) * 135847807306954097321 = (26592393391690000000 : Int) * 135847807306954097321 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G036082S = q11EdgeS005G036082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G036082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G036082S = q11EdgeS005G036082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G036082S = N3.frac (23224797722000000000) (135847807306954097321) := by simp only [q11LiteralS005G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (23224797722000000000 : Int) * (135847807306954097321 : Int) = (-29688258928032600000 : Int) * 10000 * 135847807306954097321 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G036082S) = N3.frac (-29688258928032600000) (135847807306954097321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G036082Xp = N3.frac (-29688258928032600000) (135847807306954097321) := by simp only [q11EdgeS005G036082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-29688258928032600000 : Int) * 135847807306954097321 = (-29688258928032600000 : Int) * 135847807306954097321 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G036082S) = q11EdgeS005G036082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G036082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G036082C = q11EdgeS005G036082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G036082C = N3.frac (-133847807306954097321) (135847807306954097321) := by simp only [q11LiteralS005G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (135847807306954097321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-133847807306954097321 : Int) * (27169561461390819464200 : Int) = (-30651147873292488286509 : Int) * 200 * 135847807306954097321 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G036082C) = N3.frac (-30651147873292488286509) (27169561461390819464200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G036082Yp = N3.frac (-30651147873292488286509) (27169561461390819464200) := by simp only [q11EdgeS005G036082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27169561461390819464200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-30651147873292488286509 : Int) * 27169561461390819464200 = (-30651147873292488286509 : Int) * 27169561461390819464200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G036082C) = q11EdgeS005G036082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
