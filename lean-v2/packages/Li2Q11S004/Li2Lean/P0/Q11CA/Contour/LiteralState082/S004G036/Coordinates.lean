/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G036.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G036082X : Rat := ((5605035939744992 : Rat) / 3264803286055625)
def q11EdgeS004G036082Y : Rat := ((5309078750000 : Rat) / 5223685257689)
def q11EdgeS004G036082Xp : Rat := ((-5927157525000 : Rat) / 5223685257689)
def q11EdgeS004G036082Yp : Rat := ((550907423645469 : Rat) / 1044737051537800)
theorem q11EdgeS004G036082X_exact : ellXq q11LiteralS004G036082C = q11EdgeS004G036082X := by
  have hBridge1 : q11LiteralS004G036082C = N3.frac (2405709273561) (5223685257689) := by simp only [q11LiteralS004G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (52236852576890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (2405709273561 : Int) * (52236852576890000 : Int) = (30752181643930263 : Int) * 10000 * 5223685257689 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G036082C) = N3.frac (30752181643930263) (52236852576890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (52236852576890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3264803286055625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 52236852576890000 + (30752181643930263 : Int) * 10000) * (3264803286055625 : Int) = (5605035939744992 : Int) * 10000 * 52236852576890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G036082C)) = N3.frac (5605035939744992) (3264803286055625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G036082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G036082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G036082C = N3.frac (5605035939744992) (3264803286055625) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G036082X = N3.frac (5605035939744992) (3264803286055625) := by simp only [q11EdgeS004G036082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (3264803286055625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3264803286055625 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (5605035939744992 : Int) * 3264803286055625 = (5605035939744992 : Int) * 3264803286055625 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G036082C = q11EdgeS004G036082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G036082Y_exact : ellYq q11LiteralS004G036082S = q11EdgeS004G036082Y := by
  have hBridge1 : q11LiteralS004G036082S = N3.frac (4636750000000) (5223685257689) := by simp only [q11LiteralS004G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (4636750000000 : Int) * (5223685257689 : Int) = (5309078750000 : Int) * 200 * 5223685257689 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G036082S) = N3.frac (5309078750000) (5223685257689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G036082S = (((229 : Rat) / 200) * q11LiteralS004G036082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G036082S = N3.frac (5309078750000) (5223685257689) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G036082Y = N3.frac (5309078750000) (5223685257689) := by simp only [q11EdgeS004G036082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5309078750000 : Int) * 5223685257689 = (5309078750000 : Int) * 5223685257689 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G036082S = q11EdgeS004G036082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G036082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G036082S = q11EdgeS004G036082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G036082S = N3.frac (4636750000000) (5223685257689) := by simp only [q11LiteralS004G036082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (4636750000000 : Int) * (5223685257689 : Int) = (-5927157525000 : Int) * 10000 * 5223685257689 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G036082S) = N3.frac (-5927157525000) (5223685257689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G036082Xp = N3.frac (-5927157525000) (5223685257689) := by simp only [q11EdgeS004G036082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5927157525000 : Int) * 5223685257689 = (-5927157525000 : Int) * 5223685257689 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G036082S) = q11EdgeS004G036082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G036082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G036082C = q11EdgeS004G036082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G036082C = N3.frac (2405709273561) (5223685257689) := by simp only [q11LiteralS004G036082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5223685257689 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1044737051537800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (2405709273561 : Int) * (1044737051537800 : Int) = (550907423645469 : Int) * 200 * 5223685257689 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G036082C) = N3.frac (550907423645469) (1044737051537800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G036082Yp = N3.frac (550907423645469) (1044737051537800) := by simp only [q11EdgeS004G036082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1044737051537800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1044737051537800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (550907423645469 : Int) * 1044737051537800 = (550907423645469 : Int) * 1044737051537800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G036082C) = q11EdgeS004G036082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
