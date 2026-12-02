/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G033.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G033082X : Rat := ((737363555837091577081 : Rat) / 409946365931480845000)
def q11EdgeS004G033082Y : Rat := ((79923282557500000 : Rat) / 81989273186296169)
def q11EdgeS004G033082Xp : Rat := ((-89227888291050000 : Rat) / 81989273186296169)
def q11EdgeS004G033082Yp : Rat := ((9849456440338177299 : Rat) / 16397854637259233800)
theorem q11EdgeS004G033082X_exact : ellXq q11LiteralS004G033082C = q11EdgeS004G033082X := by
  have hBridge1 : q11LiteralS004G033082C = N3.frac (43010726813703831) (81989273186296169) := by simp only [q11LiteralS004G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (819892731862961690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (43010726813703831 : Int) * (819892731862961690000 : Int) = (549806120859576071673 : Int) * 10000 * 81989273186296169 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G033082C) = N3.frac (549806120859576071673) (819892731862961690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (819892731862961690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (409946365931480845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 819892731862961690000 + (549806120859576071673 : Int) * 10000) * (409946365931480845000 : Int) = (737363555837091577081 : Int) * 10000 * 819892731862961690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G033082C)) = N3.frac (737363555837091577081) (409946365931480845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G033082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G033082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G033082C = N3.frac (737363555837091577081) (409946365931480845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G033082X = N3.frac (737363555837091577081) (409946365931480845000) := by simp only [q11EdgeS004G033082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (409946365931480845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (409946365931480845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (737363555837091577081 : Int) * 409946365931480845000 = (737363555837091577081 : Int) * 409946365931480845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G033082C = q11EdgeS004G033082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G033082Y_exact : ellYq q11LiteralS004G033082S = q11EdgeS004G033082Y := by
  have hBridge1 : q11LiteralS004G033082S = N3.frac (69801993500000000) (81989273186296169) := by simp only [q11LiteralS004G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (69801993500000000 : Int) * (81989273186296169 : Int) = (79923282557500000 : Int) * 200 * 81989273186296169 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G033082S) = N3.frac (79923282557500000) (81989273186296169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G033082S = (((229 : Rat) / 200) * q11LiteralS004G033082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G033082S = N3.frac (79923282557500000) (81989273186296169) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G033082Y = N3.frac (79923282557500000) (81989273186296169) := by simp only [q11EdgeS004G033082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (79923282557500000 : Int) * 81989273186296169 = (79923282557500000 : Int) * 81989273186296169 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G033082S = q11EdgeS004G033082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G033082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G033082S = q11EdgeS004G033082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G033082S = N3.frac (69801993500000000) (81989273186296169) := by simp only [q11LiteralS004G033082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (69801993500000000 : Int) * (81989273186296169 : Int) = (-89227888291050000 : Int) * 10000 * 81989273186296169 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G033082S) = N3.frac (-89227888291050000) (81989273186296169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G033082Xp = N3.frac (-89227888291050000) (81989273186296169) := by simp only [q11EdgeS004G033082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-89227888291050000 : Int) * 81989273186296169 = (-89227888291050000 : Int) * 81989273186296169 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G033082S) = q11EdgeS004G033082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G033082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G033082C = q11EdgeS004G033082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G033082C = N3.frac (43010726813703831) (81989273186296169) := by simp only [q11LiteralS004G033082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (81989273186296169 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (16397854637259233800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (43010726813703831 : Int) * (16397854637259233800 : Int) = (9849456440338177299 : Int) * 200 * 81989273186296169 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G033082C) = N3.frac (9849456440338177299) (16397854637259233800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G033082Yp = N3.frac (9849456440338177299) (16397854637259233800) := by simp only [q11EdgeS004G033082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (16397854637259233800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16397854637259233800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (9849456440338177299 : Int) * 16397854637259233800 = (9849456440338177299 : Int) * 16397854637259233800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G033082C) = q11EdgeS004G033082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
