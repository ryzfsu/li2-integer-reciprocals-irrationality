/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G026.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G026082X : Rat := ((12026966687917551602929 : Rat) / 5033510732905781605000)
def q11EdgeS002G026082Y : Rat := ((187474603310000000 : Rat) / 1006702146581156321)
def q11EdgeS002G026082Xp : Rat := ((-209300249267400000 : Rat) / 1006702146581156321)
def q11EdgeS002G026082Yp : Rat := ((227465208432915202491 : Rat) / 201340429316231264200)
theorem q11EdgeS002G026082X_exact : ellXq q11LiteralS002G026082C = q11EdgeS002G026082X := by
  have hBridge1 : q11LiteralS002G026082C = N3.frac (993297853418843679) (1006702146581156321) := by simp only [q11LiteralS002G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10067021465811563210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (993297853418843679 : Int) * (10067021465811563210000 : Int) = (12697326460253078748657 : Int) * 10000 * 1006702146581156321 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G026082C) = N3.frac (12697326460253078748657) (10067021465811563210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10067021465811563210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5033510732905781605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10067021465811563210000 + (12697326460253078748657 : Int) * 10000) * (5033510732905781605000 : Int) = (12026966687917551602929 : Int) * 10000 * 10067021465811563210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G026082C)) = N3.frac (12026966687917551602929) (5033510732905781605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G026082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G026082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G026082C = N3.frac (12026966687917551602929) (5033510732905781605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G026082X = N3.frac (12026966687917551602929) (5033510732905781605000) := by simp only [q11EdgeS002G026082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5033510732905781605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5033510732905781605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12026966687917551602929 : Int) * 5033510732905781605000 = (12026966687917551602929 : Int) * 5033510732905781605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G026082C = q11EdgeS002G026082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G026082Y_exact : ellYq q11LiteralS002G026082S = q11EdgeS002G026082Y := by
  have hBridge1 : q11LiteralS002G026082S = N3.frac (163733278000000000) (1006702146581156321) := by simp only [q11LiteralS002G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (163733278000000000 : Int) * (1006702146581156321 : Int) = (187474603310000000 : Int) * 200 * 1006702146581156321 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G026082S) = N3.frac (187474603310000000) (1006702146581156321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G026082S = (((229 : Rat) / 200) * q11LiteralS002G026082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G026082S = N3.frac (187474603310000000) (1006702146581156321) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G026082Y = N3.frac (187474603310000000) (1006702146581156321) := by simp only [q11EdgeS002G026082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (187474603310000000 : Int) * 1006702146581156321 = (187474603310000000 : Int) * 1006702146581156321 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G026082S = q11EdgeS002G026082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G026082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G026082S = q11EdgeS002G026082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G026082S = N3.frac (163733278000000000) (1006702146581156321) := by simp only [q11LiteralS002G026082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (163733278000000000 : Int) * (1006702146581156321 : Int) = (-209300249267400000 : Int) * 10000 * 1006702146581156321 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G026082S) = N3.frac (-209300249267400000) (1006702146581156321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G026082Xp = N3.frac (-209300249267400000) (1006702146581156321) := by simp only [q11EdgeS002G026082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-209300249267400000 : Int) * 1006702146581156321 = (-209300249267400000 : Int) * 1006702146581156321 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G026082S) = q11EdgeS002G026082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G026082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G026082C = q11EdgeS002G026082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G026082C = N3.frac (993297853418843679) (1006702146581156321) := by simp only [q11LiteralS002G026082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1006702146581156321 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (201340429316231264200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (993297853418843679 : Int) * (201340429316231264200 : Int) = (227465208432915202491 : Int) * 200 * 1006702146581156321 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G026082C) = N3.frac (227465208432915202491) (201340429316231264200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G026082Yp = N3.frac (227465208432915202491) (201340429316231264200) := by simp only [q11EdgeS002G026082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (201340429316231264200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (201340429316231264200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (227465208432915202491 : Int) * 201340429316231264200 = (227465208432915202491 : Int) * 201340429316231264200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G026082C) = q11EdgeS002G026082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
