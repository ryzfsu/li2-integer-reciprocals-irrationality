/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G015.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G015082X : Rat := ((260912745932037529 : Rat) / 390560945858605000)
def q11EdgeS005G015082Y : Rat := ((83445435950000 : Rat) / 78112189171721)
def q11EdgeS005G015082Xp : Rat := ((-93160088013000 : Rat) / 78112189171721)
def q11EdgeS005G015082Yp : Rat := ((-6437691320324109 : Rat) / 15622437834344200)
theorem q11EdgeS005G015082X_exact : ellXq q11LiteralS005G015082C = q11EdgeS005G015082X := by
  have hBridge1 : q11LiteralS005G015082C = N3.frac (-28112189171721) (78112189171721) := by simp only [q11LiteralS005G015082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (781121891717210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-28112189171721 : Int) * (781121891717210000 : Int) = (-359358114182109543 : Int) * 10000 * 78112189171721 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G015082C) = N3.frac (-359358114182109543) (781121891717210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (781121891717210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 781121891717210000 + (-359358114182109543 : Int) * 10000) * (390560945858605000 : Int) = (260912745932037529 : Int) * 10000 * 781121891717210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G015082C)) = N3.frac (260912745932037529) (390560945858605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G015082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G015082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G015082C = N3.frac (260912745932037529) (390560945858605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G015082X = N3.frac (260912745932037529) (390560945858605000) := by simp only [q11EdgeS005G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (390560945858605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (260912745932037529 : Int) * 390560945858605000 = (260912745932037529 : Int) * 390560945858605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G015082C = q11EdgeS005G015082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G015082Y_exact : ellYq q11LiteralS005G015082S = q11EdgeS005G015082Y := by
  have hBridge1 : q11LiteralS005G015082S = N3.frac (72878110000000) (78112189171721) := by simp only [q11LiteralS005G015082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (72878110000000 : Int) * (78112189171721 : Int) = (83445435950000 : Int) * 200 * 78112189171721 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G015082S) = N3.frac (83445435950000) (78112189171721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G015082S = (((229 : Rat) / 200) * q11LiteralS005G015082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G015082S = N3.frac (83445435950000) (78112189171721) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G015082Y = N3.frac (83445435950000) (78112189171721) := by simp only [q11EdgeS005G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83445435950000 : Int) * 78112189171721 = (83445435950000 : Int) * 78112189171721 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G015082S = q11EdgeS005G015082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G015082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G015082S = q11EdgeS005G015082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G015082S = N3.frac (72878110000000) (78112189171721) := by simp only [q11LiteralS005G015082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (72878110000000 : Int) * (78112189171721 : Int) = (-93160088013000 : Int) * 10000 * 78112189171721 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G015082S) = N3.frac (-93160088013000) (78112189171721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G015082Xp = N3.frac (-93160088013000) (78112189171721) := by simp only [q11EdgeS005G015082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-93160088013000 : Int) * 78112189171721 = (-93160088013000 : Int) * 78112189171721 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G015082S) = q11EdgeS005G015082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G015082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G015082C = q11EdgeS005G015082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G015082C = N3.frac (-28112189171721) (78112189171721) := by simp only [q11LiteralS005G015082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (78112189171721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-28112189171721 : Int) * (15622437834344200 : Int) = (-6437691320324109 : Int) * 200 * 78112189171721 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G015082C) = N3.frac (-6437691320324109) (15622437834344200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G015082Yp = N3.frac (-6437691320324109) (15622437834344200) := by simp only [q11EdgeS005G015082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15622437834344200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-6437691320324109 : Int) * 15622437834344200 = (-6437691320324109 : Int) * 15622437834344200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G015082C) = q11EdgeS005G015082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
