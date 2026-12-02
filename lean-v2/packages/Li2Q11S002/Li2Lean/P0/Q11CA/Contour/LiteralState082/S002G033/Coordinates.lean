/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G033.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G033082X : Rat := ((45876616752774401 : Rat) / 19218764272370000)
def q11EdgeS002G033082Y : Rat := ((3049582265625 : Rat) / 15375011417896)
def q11EdgeS002G033082Xp : Rat := ((-6809224471875 : Rat) / 30750022835792)
def q11EdgeS002G033082Yp : Rat := ((108363992997713 : Rat) / 96093821361850)
theorem q11EdgeS002G033082X_exact : ellXq q11LiteralS002G033082C = q11EdgeS002G033082X := by
  have hBridge1 : q11LiteralS002G033082C = N3.frac (1892820838388) (1921876427237) := by simp only [q11LiteralS002G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1921876427237 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4804691068092500 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (1892820838388 : Int) * (4804691068092500 : Int) = (6048982194278451 : Int) * 10000 * 1921876427237 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G033082C) = N3.frac (6048982194278451) (4804691068092500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (4804691068092500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19218764272370000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 4804691068092500 + (6048982194278451 : Int) * 10000) * (19218764272370000 : Int) = (45876616752774401 : Int) * 10000 * 4804691068092500 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G033082C)) = N3.frac (45876616752774401) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G033082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G033082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G033082C = N3.frac (45876616752774401) (19218764272370000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := by simp only [q11EdgeS002G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (19218764272370000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19218764272370000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (45876616752774401 : Int) * 19218764272370000 = (45876616752774401 : Int) * 19218764272370000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G033082C = q11EdgeS002G033082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G033082Y_exact : ellYq q11LiteralS002G033082S = q11EdgeS002G033082Y := by
  have hBridge1 : q11LiteralS002G033082S = N3.frac (332923828125) (1921876427237) := by simp only [q11LiteralS002G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1921876427237 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15375011417896 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (332923828125 : Int) * (15375011417896 : Int) = (3049582265625 : Int) * 200 * 1921876427237 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G033082S) = N3.frac (3049582265625) (15375011417896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G033082S = (((229 : Rat) / 200) * q11LiteralS002G033082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G033082S = N3.frac (3049582265625) (15375011417896) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := by simp only [q11EdgeS002G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (15375011417896 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (15375011417896 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3049582265625 : Int) * 15375011417896 = (3049582265625 : Int) * 15375011417896 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G033082S = q11EdgeS002G033082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G033082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G033082S = q11EdgeS002G033082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G033082S = N3.frac (332923828125) (1921876427237) := by simp only [q11LiteralS002G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1921876427237 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (30750022835792 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (332923828125 : Int) * (30750022835792 : Int) = (-6809224471875 : Int) * 10000 * 1921876427237 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G033082S) = N3.frac (-6809224471875) (30750022835792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G033082Xp = N3.frac (-6809224471875) (30750022835792) := by simp only [q11EdgeS002G033082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (30750022835792 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (30750022835792 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-6809224471875 : Int) * 30750022835792 = (-6809224471875 : Int) * 30750022835792 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G033082S) = q11EdgeS002G033082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G033082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G033082C = q11EdgeS002G033082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G033082C = N3.frac (1892820838388) (1921876427237) := by simp only [q11LiteralS002G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1921876427237 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (96093821361850 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1892820838388 : Int) * (96093821361850 : Int) = (108363992997713 : Int) * 200 * 1921876427237 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G033082C) = N3.frac (108363992997713) (96093821361850) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082Yp = N3.frac (108363992997713) (96093821361850) := by simp only [q11EdgeS002G033082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (96093821361850 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (96093821361850 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (108363992997713 : Int) * 96093821361850 = (108363992997713 : Int) * 96093821361850 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G033082C) = q11EdgeS002G033082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
