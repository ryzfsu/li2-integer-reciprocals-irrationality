/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G034.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G034082X : Rat := ((-28681297924906899205631 : Rat) / 276060572069952724405000)
def q11EdgeS005G034082Y : Rat := ((16861012697890000000 : Rat) / 55212114413990544881)
def q11EdgeS005G034082Xp : Rat := ((-18823958542980600000 : Rat) / 55212114413990544881)
def q11EdgeS005G034082Yp : Rat := ((-12185574200803834777749 : Rat) / 11042422882798108976200)
theorem q11EdgeS005G034082X_exact : ellXq q11LiteralS005G034082C = q11EdgeS005G034082X := by
  have hBridge1 : q11LiteralS005G034082C = N3.frac (-53212114413990544881) (55212114413990544881) := by simp only [q11LiteralS005G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (552121144139905448810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-53212114413990544881 : Int) * (552121144139905448810000 : Int) = (-680210458554041135213823 : Int) * 10000 * 55212114413990544881 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G034082C) = N3.frac (-680210458554041135213823) (552121144139905448810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (552121144139905448810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 552121144139905448810000 + (-680210458554041135213823 : Int) * 10000) * (276060572069952724405000 : Int) = (-28681297924906899205631 : Int) * 10000 * 552121144139905448810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G034082C)) = N3.frac (-28681297924906899205631) (276060572069952724405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G034082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G034082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G034082C = N3.frac (-28681297924906899205631) (276060572069952724405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G034082X = N3.frac (-28681297924906899205631) (276060572069952724405000) := by simp only [q11EdgeS005G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (276060572069952724405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-28681297924906899205631 : Int) * 276060572069952724405000 = (-28681297924906899205631 : Int) * 276060572069952724405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G034082C = q11EdgeS005G034082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G034082Y_exact : ellYq q11LiteralS005G034082S = q11EdgeS005G034082Y := by
  have hBridge1 : q11LiteralS005G034082S = N3.frac (14725775282000000000) (55212114413990544881) := by simp only [q11LiteralS005G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (14725775282000000000 : Int) * (55212114413990544881 : Int) = (16861012697890000000 : Int) * 200 * 55212114413990544881 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G034082S) = N3.frac (16861012697890000000) (55212114413990544881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G034082S = (((229 : Rat) / 200) * q11LiteralS005G034082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G034082S = N3.frac (16861012697890000000) (55212114413990544881) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G034082Y = N3.frac (16861012697890000000) (55212114413990544881) := by simp only [q11EdgeS005G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16861012697890000000 : Int) * 55212114413990544881 = (16861012697890000000 : Int) * 55212114413990544881 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G034082S = q11EdgeS005G034082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G034082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G034082S = q11EdgeS005G034082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G034082S = N3.frac (14725775282000000000) (55212114413990544881) := by simp only [q11LiteralS005G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (14725775282000000000 : Int) * (55212114413990544881 : Int) = (-18823958542980600000 : Int) * 10000 * 55212114413990544881 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G034082S) = N3.frac (-18823958542980600000) (55212114413990544881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G034082Xp = N3.frac (-18823958542980600000) (55212114413990544881) := by simp only [q11EdgeS005G034082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-18823958542980600000 : Int) * 55212114413990544881 = (-18823958542980600000 : Int) * 55212114413990544881 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G034082S) = q11EdgeS005G034082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G034082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G034082C = q11EdgeS005G034082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G034082C = N3.frac (-53212114413990544881) (55212114413990544881) := by simp only [q11LiteralS005G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (55212114413990544881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-53212114413990544881 : Int) * (11042422882798108976200 : Int) = (-12185574200803834777749 : Int) * 200 * 55212114413990544881 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G034082C) = N3.frac (-12185574200803834777749) (11042422882798108976200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G034082Yp = N3.frac (-12185574200803834777749) (11042422882798108976200) := by simp only [q11EdgeS005G034082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (11042422882798108976200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-12185574200803834777749 : Int) * 11042422882798108976200 = (-12185574200803834777749 : Int) * 11042422882798108976200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G034082C) = q11EdgeS005G034082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
