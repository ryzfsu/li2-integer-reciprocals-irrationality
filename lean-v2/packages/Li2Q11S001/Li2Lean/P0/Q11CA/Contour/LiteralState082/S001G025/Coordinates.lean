/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G025.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G025082X : Rat := ((3007525349919729131329 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082Y : Rat := ((28785401905000000 : Rat) / 250632024074927921)
def q11EdgeS001G025082Xp : Rat := ((-32136575768700000 : Rat) / 250632024074927921)
def q11EdgeS001G025082Yp : Rat := ((57105266486841506091 : Rat) / 50126404814985584200)
theorem q11EdgeS001G025082X_exact : ellXq q11LiteralS001G025082C = q11EdgeS001G025082X := by
  have hBridge1 : q11LiteralS001G025082C = N3.frac (249367975925072079) (250632024074927921) := by simp only [q11LiteralS001G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2506320240749279210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249367975925072079 : Int) * (2506320240749279210000 : Int) = (3187670836250196385857 : Int) * 10000 * 250632024074927921 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G025082C) = N3.frac (3187670836250196385857) (2506320240749279210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2506320240749279210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1253160120374639605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2506320240749279210000 + (3187670836250196385857 : Int) * 10000) * (1253160120374639605000 : Int) = (3007525349919729131329 : Int) * 10000 * 2506320240749279210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G025082C)) = N3.frac (3007525349919729131329) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G025082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G025082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G025082C = N3.frac (3007525349919729131329) (1253160120374639605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := by simp only [q11EdgeS001G025082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1253160120374639605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1253160120374639605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007525349919729131329 : Int) * 1253160120374639605000 = (3007525349919729131329 : Int) * 1253160120374639605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G025082C = q11EdgeS001G025082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G025082Y_exact : ellYq q11LiteralS001G025082S = q11EdgeS001G025082Y := by
  have hBridge1 : q11LiteralS001G025082S = N3.frac (25140089000000000) (250632024074927921) := by simp only [q11LiteralS001G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (25140089000000000 : Int) * (250632024074927921 : Int) = (28785401905000000 : Int) * 200 * 250632024074927921 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G025082S) = N3.frac (28785401905000000) (250632024074927921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G025082S = (((229 : Rat) / 200) * q11LiteralS001G025082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G025082S = N3.frac (28785401905000000) (250632024074927921) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := by simp only [q11EdgeS001G025082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (28785401905000000 : Int) * 250632024074927921 = (28785401905000000 : Int) * 250632024074927921 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G025082S = q11EdgeS001G025082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G025082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G025082S = q11EdgeS001G025082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G025082S = N3.frac (25140089000000000) (250632024074927921) := by simp only [q11LiteralS001G025082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (25140089000000000 : Int) * (250632024074927921 : Int) = (-32136575768700000 : Int) * 10000 * 250632024074927921 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G025082S) = N3.frac (-32136575768700000) (250632024074927921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G025082Xp = N3.frac (-32136575768700000) (250632024074927921) := by simp only [q11EdgeS001G025082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-32136575768700000 : Int) * 250632024074927921 = (-32136575768700000 : Int) * 250632024074927921 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G025082S) = q11EdgeS001G025082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G025082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G025082C = q11EdgeS001G025082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G025082C = N3.frac (249367975925072079) (250632024074927921) := by simp only [q11LiteralS001G025082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250632024074927921 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50126404814985584200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249367975925072079 : Int) * (50126404814985584200 : Int) = (57105266486841506091 : Int) * 200 * 250632024074927921 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G025082C) = N3.frac (57105266486841506091) (50126404814985584200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082Yp = N3.frac (57105266486841506091) (50126404814985584200) := by simp only [q11EdgeS001G025082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50126404814985584200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50126404814985584200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57105266486841506091 : Int) * 50126404814985584200 = (57105266486841506091 : Int) * 50126404814985584200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G025082C) = q11EdgeS001G025082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
