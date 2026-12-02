/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G011.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G011082X : Rat := ((46964924777471382361 : Rat) / 19764773452254445000)
def q11EdgeS003G011082Y : Rat := ((978128129375000 : Rat) / 3952954690450889)
def q11EdgeS003G011082Xp : Rat := ((-1092001037362500 : Rat) / 3952954690450889)
def q11EdgeS003G011082Yp : Rat := ((883835875886746419 : Rat) / 790590938090177800)
theorem q11EdgeS003G011082X_exact : ellXq q11LiteralS003G011082C = q11EdgeS003G011082X := by
  have hBridge1 : q11LiteralS003G011082C = N3.frac (3859545309549111) (3952954690450889) := by simp only [q11LiteralS003G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (39529546904508890000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (3859545309549111 : Int) * (39529546904508890000 : Int) = (49336567691966285913 : Int) * 10000 * 3952954690450889 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G011082C) = N3.frac (49336567691966285913) (39529546904508890000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (39529546904508890000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (19764773452254445000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 39529546904508890000 + (49336567691966285913 : Int) * 10000) * (19764773452254445000 : Int) = (46964924777471382361 : Int) * 10000 * 39529546904508890000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G011082C)) = N3.frac (46964924777471382361) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G011082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G011082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G011082C = N3.frac (46964924777471382361) (19764773452254445000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := by simp only [q11EdgeS003G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (19764773452254445000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (19764773452254445000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (46964924777471382361 : Int) * 19764773452254445000 = (46964924777471382361 : Int) * 19764773452254445000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G011082C = q11EdgeS003G011082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G011082Y_exact : ellYq q11LiteralS003G011082S = q11EdgeS003G011082Y := by
  have hBridge1 : q11LiteralS003G011082S = N3.frac (854260375000000) (3952954690450889) := by simp only [q11LiteralS003G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (854260375000000 : Int) * (3952954690450889 : Int) = (978128129375000 : Int) * 200 * 3952954690450889 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G011082S) = N3.frac (978128129375000) (3952954690450889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G011082S = (((229 : Rat) / 200) * q11LiteralS003G011082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G011082S = N3.frac (978128129375000) (3952954690450889) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := by simp only [q11EdgeS003G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (978128129375000 : Int) * 3952954690450889 = (978128129375000 : Int) * 3952954690450889 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G011082S = q11EdgeS003G011082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G011082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G011082S = q11EdgeS003G011082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G011082S = N3.frac (854260375000000) (3952954690450889) := by simp only [q11LiteralS003G011082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (854260375000000 : Int) * (3952954690450889 : Int) = (-1092001037362500 : Int) * 10000 * 3952954690450889 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G011082S) = N3.frac (-1092001037362500) (3952954690450889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G011082Xp = N3.frac (-1092001037362500) (3952954690450889) := by simp only [q11EdgeS003G011082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1092001037362500 : Int) * 3952954690450889 = (-1092001037362500 : Int) * 3952954690450889 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G011082S) = q11EdgeS003G011082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G011082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G011082C = q11EdgeS003G011082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G011082C = N3.frac (3859545309549111) (3952954690450889) := by simp only [q11LiteralS003G011082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3952954690450889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (790590938090177800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (3859545309549111 : Int) * (790590938090177800 : Int) = (883835875886746419 : Int) * 200 * 3952954690450889 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G011082C) = N3.frac (883835875886746419) (790590938090177800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082Yp = N3.frac (883835875886746419) (790590938090177800) := by simp only [q11EdgeS003G011082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (790590938090177800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (790590938090177800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (883835875886746419 : Int) * 790590938090177800 = (883835875886746419 : Int) * 790590938090177800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G011082C) = q11EdgeS003G011082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
