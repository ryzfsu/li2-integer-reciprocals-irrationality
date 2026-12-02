/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G017.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G017082X : Rat := ((745635846085159952561 : Rat) / 354871197835153445000)
def q11EdgeS004G017082Y : Rat := ((52701849892500000 : Rat) / 70974239567030689)
def q11EdgeS004G017082Xp : Rat := ((-58837357831950000 : Rat) / 70974239567030689)
def q11EdgeS004G017082Yp : Rat := ((12371899139149972219 : Rat) / 14194847913406137800)
theorem q11EdgeS004G017082X_exact : ellXq q11LiteralS004G017082C = q11EdgeS004G017082X := by
  have hBridge1 : q11LiteralS004G017082C = N3.frac (54025760432969311) (70974239567030689) := by simp only [q11LiteralS004G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (709742395670306890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (54025760432969311 : Int) * (709742395670306890000 : Int) = (690611295614646702513 : Int) * 10000 * 70974239567030689 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G017082C) = N3.frac (690611295614646702513) (709742395670306890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (709742395670306890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (354871197835153445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 709742395670306890000 + (690611295614646702513 : Int) * 10000) * (354871197835153445000 : Int) = (745635846085159952561 : Int) * 10000 * 709742395670306890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G017082C)) = N3.frac (745635846085159952561) (354871197835153445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G017082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G017082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G017082C = N3.frac (745635846085159952561) (354871197835153445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G017082X = N3.frac (745635846085159952561) (354871197835153445000) := by simp only [q11EdgeS004G017082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (354871197835153445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (354871197835153445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (745635846085159952561 : Int) * 354871197835153445000 = (745635846085159952561 : Int) * 354871197835153445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G017082C = q11EdgeS004G017082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G017082Y_exact : ellYq q11LiteralS004G017082S = q11EdgeS004G017082Y := by
  have hBridge1 : q11LiteralS004G017082S = N3.frac (46027816500000000) (70974239567030689) := by simp only [q11LiteralS004G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (46027816500000000 : Int) * (70974239567030689 : Int) = (52701849892500000 : Int) * 200 * 70974239567030689 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G017082S) = N3.frac (52701849892500000) (70974239567030689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G017082S = (((229 : Rat) / 200) * q11LiteralS004G017082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G017082S = N3.frac (52701849892500000) (70974239567030689) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G017082Y = N3.frac (52701849892500000) (70974239567030689) := by simp only [q11EdgeS004G017082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52701849892500000 : Int) * 70974239567030689 = (52701849892500000 : Int) * 70974239567030689 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G017082S = q11EdgeS004G017082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G017082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G017082S = q11EdgeS004G017082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G017082S = N3.frac (46027816500000000) (70974239567030689) := by simp only [q11LiteralS004G017082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (46027816500000000 : Int) * (70974239567030689 : Int) = (-58837357831950000 : Int) * 10000 * 70974239567030689 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G017082S) = N3.frac (-58837357831950000) (70974239567030689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G017082Xp = N3.frac (-58837357831950000) (70974239567030689) := by simp only [q11EdgeS004G017082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-58837357831950000 : Int) * 70974239567030689 = (-58837357831950000 : Int) * 70974239567030689 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G017082S) = q11EdgeS004G017082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G017082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G017082C = q11EdgeS004G017082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G017082C = N3.frac (54025760432969311) (70974239567030689) := by simp only [q11LiteralS004G017082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (70974239567030689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (14194847913406137800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (54025760432969311 : Int) * (14194847913406137800 : Int) = (12371899139149972219 : Int) * 200 * 70974239567030689 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G017082C) = N3.frac (12371899139149972219) (14194847913406137800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G017082Yp = N3.frac (12371899139149972219) (14194847913406137800) := by simp only [q11EdgeS004G017082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (14194847913406137800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (14194847913406137800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12371899139149972219 : Int) * 14194847913406137800 = (12371899139149972219 : Int) * 14194847913406137800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G017082C) = q11EdgeS004G017082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
