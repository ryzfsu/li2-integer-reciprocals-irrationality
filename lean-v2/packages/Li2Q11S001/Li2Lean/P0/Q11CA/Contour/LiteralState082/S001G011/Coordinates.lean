/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G011.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G011082X : Rat := ((12030827032068942204529 : Rat) / 5007809373708773605000)
def q11EdgeS001G011082Y : Rat := ((90502084690000000 : Rat) / 1001561874741754721)
def q11EdgeS001G011082Xp : Rat := ((-101038266252600000 : Rat) / 1001561874741754721)
def q11EdgeS001G011082Yp : Rat := ((228642330684138168891 : Rat) / 200312374948350944200)
theorem q11EdgeS001G011082X_exact : ellXq q11LiteralS001G011082C = q11EdgeS001G011082X := by
  have hBridge1 : q11LiteralS001G011082C = N3.frac (998438125258245279) (1001561874741754721) := by simp only [q11LiteralS001G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10015618747417547210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (998438125258245279 : Int) * (10015618747417547210000 : Int) = (12763034555176149401457 : Int) * 10000 * 1001561874741754721 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G011082C) = N3.frac (12763034555176149401457) (10015618747417547210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10015618747417547210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5007809373708773605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10015618747417547210000 + (12763034555176149401457 : Int) * 10000) * (5007809373708773605000 : Int) = (12030827032068942204529 : Int) * 10000 * 10015618747417547210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G011082C)) = N3.frac (12030827032068942204529) (5007809373708773605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G011082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G011082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G011082C = N3.frac (12030827032068942204529) (5007809373708773605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G011082X = N3.frac (12030827032068942204529) (5007809373708773605000) := by simp only [q11EdgeS001G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5007809373708773605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5007809373708773605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12030827032068942204529 : Int) * 5007809373708773605000 = (12030827032068942204529 : Int) * 5007809373708773605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G011082C = q11EdgeS001G011082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G011082Y_exact : ellYq q11LiteralS001G011082S = q11EdgeS001G011082Y := by
  have hBridge1 : q11LiteralS001G011082S = N3.frac (79041122000000000) (1001561874741754721) := by simp only [q11LiteralS001G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (79041122000000000 : Int) * (1001561874741754721 : Int) = (90502084690000000 : Int) * 200 * 1001561874741754721 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G011082S) = N3.frac (90502084690000000) (1001561874741754721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G011082S = (((229 : Rat) / 200) * q11LiteralS001G011082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G011082S = N3.frac (90502084690000000) (1001561874741754721) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G011082Y = N3.frac (90502084690000000) (1001561874741754721) := by simp only [q11EdgeS001G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (90502084690000000 : Int) * 1001561874741754721 = (90502084690000000 : Int) * 1001561874741754721 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G011082S = q11EdgeS001G011082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G011082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G011082S = q11EdgeS001G011082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G011082S = N3.frac (79041122000000000) (1001561874741754721) := by simp only [q11LiteralS001G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (79041122000000000 : Int) * (1001561874741754721 : Int) = (-101038266252600000 : Int) * 10000 * 1001561874741754721 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G011082S) = N3.frac (-101038266252600000) (1001561874741754721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G011082Xp = N3.frac (-101038266252600000) (1001561874741754721) := by simp only [q11EdgeS001G011082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-101038266252600000 : Int) * 1001561874741754721 = (-101038266252600000 : Int) * 1001561874741754721 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G011082S) = q11EdgeS001G011082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G011082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G011082C = q11EdgeS001G011082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G011082C = N3.frac (998438125258245279) (1001561874741754721) := by simp only [q11LiteralS001G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001561874741754721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200312374948350944200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (998438125258245279 : Int) * (200312374948350944200 : Int) = (228642330684138168891 : Int) * 200 * 1001561874741754721 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G011082C) = N3.frac (228642330684138168891) (200312374948350944200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G011082Yp = N3.frac (228642330684138168891) (200312374948350944200) := by simp only [q11EdgeS001G011082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200312374948350944200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200312374948350944200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228642330684138168891 : Int) * 200312374948350944200 = (228642330684138168891 : Int) * 200312374948350944200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G011082C) = q11EdgeS001G011082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
