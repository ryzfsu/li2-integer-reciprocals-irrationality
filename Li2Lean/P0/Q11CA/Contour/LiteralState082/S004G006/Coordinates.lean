/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G006.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G006082X : Rat := ((2991846231376852944161 : Rat) / 1357548392963695445000)
def q11EdgeS004G006082Y : Rat := ((167927741535000000 : Rat) / 271509678592739089)
def q11EdgeS004G006082Xp : Rat := ((-187477757208900000 : Rat) / 271509678592739089)
def q11EdgeS004G006082Yp : Rat := ((52324283602262748619 : Rat) / 54301935718547817800)
theorem q11EdgeS004G006082X_exact : ellXq q11LiteralS004G006082C = q11EdgeS004G006082X := by
  have hBridge1 : q11LiteralS004G006082C = N3.frac (228490321407260911) (271509678592739089) := by simp only [q11LiteralS004G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2715096785927390890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (228490321407260911 : Int) * (2715096785927390890000 : Int) = (2920791778549016225313 : Int) * 10000 * 271509678592739089 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G006082C) = N3.frac (2920791778549016225313) (2715096785927390890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2715096785927390890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1357548392963695445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2715096785927390890000 + (2920791778549016225313 : Int) * 10000) * (1357548392963695445000 : Int) = (2991846231376852944161 : Int) * 10000 * 2715096785927390890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G006082C)) = N3.frac (2991846231376852944161) (1357548392963695445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G006082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G006082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G006082C = N3.frac (2991846231376852944161) (1357548392963695445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G006082X = N3.frac (2991846231376852944161) (1357548392963695445000) := by simp only [q11EdgeS004G006082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1357548392963695445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1357548392963695445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2991846231376852944161 : Int) * 1357548392963695445000 = (2991846231376852944161 : Int) * 1357548392963695445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G006082C = q11EdgeS004G006082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G006082Y_exact : ellYq q11LiteralS004G006082S = q11EdgeS004G006082Y := by
  have hBridge1 : q11LiteralS004G006082S = N3.frac (146661783000000000) (271509678592739089) := by simp only [q11LiteralS004G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (146661783000000000 : Int) * (271509678592739089 : Int) = (167927741535000000 : Int) * 200 * 271509678592739089 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G006082S) = N3.frac (167927741535000000) (271509678592739089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G006082S = (((229 : Rat) / 200) * q11LiteralS004G006082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G006082S = N3.frac (167927741535000000) (271509678592739089) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G006082Y = N3.frac (167927741535000000) (271509678592739089) := by simp only [q11EdgeS004G006082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (167927741535000000 : Int) * 271509678592739089 = (167927741535000000 : Int) * 271509678592739089 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G006082S = q11EdgeS004G006082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G006082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G006082S = q11EdgeS004G006082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G006082S = N3.frac (146661783000000000) (271509678592739089) := by simp only [q11LiteralS004G006082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (146661783000000000 : Int) * (271509678592739089 : Int) = (-187477757208900000 : Int) * 10000 * 271509678592739089 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G006082S) = N3.frac (-187477757208900000) (271509678592739089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G006082Xp = N3.frac (-187477757208900000) (271509678592739089) := by simp only [q11EdgeS004G006082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-187477757208900000 : Int) * 271509678592739089 = (-187477757208900000 : Int) * 271509678592739089 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G006082S) = q11EdgeS004G006082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G006082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G006082C = q11EdgeS004G006082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G006082C = N3.frac (228490321407260911) (271509678592739089) := by simp only [q11LiteralS004G006082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (271509678592739089 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (54301935718547817800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (228490321407260911 : Int) * (54301935718547817800 : Int) = (52324283602262748619 : Int) * 200 * 271509678592739089 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G006082C) = N3.frac (52324283602262748619) (54301935718547817800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G006082Yp = N3.frac (52324283602262748619) (54301935718547817800) := by simp only [q11EdgeS004G006082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (54301935718547817800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (54301935718547817800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (52324283602262748619 : Int) * 54301935718547817800 = (52324283602262748619 : Int) * 54301935718547817800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G006082C) = q11EdgeS004G006082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
