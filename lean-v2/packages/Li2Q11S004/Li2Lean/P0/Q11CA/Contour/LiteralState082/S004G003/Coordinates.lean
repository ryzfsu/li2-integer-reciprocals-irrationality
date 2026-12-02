/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G003.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G003082X : Rat := ((479033973117136839209 : Rat) / 214953574453150205000)
def q11EdgeS004G003082Y : Rat := ((25046842482000000 : Rat) / 42990714890630041)
def q11EdgeS004G003082Xp : Rat := ((-27962776196280000 : Rat) / 42990714890630041)
def q11EdgeS004G003082Yp : Rat := ((8475126290045720611 : Rat) / 8598142978126008200)
theorem q11EdgeS004G003082X_exact : ellXq q11LiteralS004G003082C = q11EdgeS004G003082X := by
  have hBridge1 : q11LiteralS004G003082C = N3.frac (37009285109369959) (42990714890630041) := by simp only [q11LiteralS004G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (429907148906300410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (37009285109369959 : Int) * (429907148906300410000 : Int) = (473089691553076185897 : Int) * 10000 * 42990714890630041 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G003082C) = N3.frac (473089691553076185897) (429907148906300410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (429907148906300410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (214953574453150205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 429907148906300410000 + (473089691553076185897 : Int) * 10000) * (214953574453150205000 : Int) = (479033973117136839209 : Int) * 10000 * 429907148906300410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G003082C)) = N3.frac (479033973117136839209) (214953574453150205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G003082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G003082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G003082C = N3.frac (479033973117136839209) (214953574453150205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G003082X = N3.frac (479033973117136839209) (214953574453150205000) := by simp only [q11EdgeS004G003082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (214953574453150205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (214953574453150205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (479033973117136839209 : Int) * 214953574453150205000 = (479033973117136839209 : Int) * 214953574453150205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G003082C = q11EdgeS004G003082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G003082Y_exact : ellYq q11LiteralS004G003082S = q11EdgeS004G003082Y := by
  have hBridge1 : q11LiteralS004G003082S = N3.frac (21874971600000000) (42990714890630041) := by simp only [q11LiteralS004G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (21874971600000000 : Int) * (42990714890630041 : Int) = (25046842482000000 : Int) * 200 * 42990714890630041 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G003082S) = N3.frac (25046842482000000) (42990714890630041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G003082S = (((229 : Rat) / 200) * q11LiteralS004G003082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G003082S = N3.frac (25046842482000000) (42990714890630041) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G003082Y = N3.frac (25046842482000000) (42990714890630041) := by simp only [q11EdgeS004G003082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25046842482000000 : Int) * 42990714890630041 = (25046842482000000 : Int) * 42990714890630041 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G003082S = q11EdgeS004G003082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G003082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G003082S = q11EdgeS004G003082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G003082S = N3.frac (21874971600000000) (42990714890630041) := by simp only [q11LiteralS004G003082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (21874971600000000 : Int) * (42990714890630041 : Int) = (-27962776196280000 : Int) * 10000 * 42990714890630041 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G003082S) = N3.frac (-27962776196280000) (42990714890630041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G003082Xp = N3.frac (-27962776196280000) (42990714890630041) := by simp only [q11EdgeS004G003082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-27962776196280000 : Int) * 42990714890630041 = (-27962776196280000 : Int) * 42990714890630041 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G003082S) = q11EdgeS004G003082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G003082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G003082C = q11EdgeS004G003082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G003082C = N3.frac (37009285109369959) (42990714890630041) := by simp only [q11LiteralS004G003082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (42990714890630041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (8598142978126008200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (37009285109369959 : Int) * (8598142978126008200 : Int) = (8475126290045720611 : Int) * 200 * 42990714890630041 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G003082C) = N3.frac (8475126290045720611) (8598142978126008200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G003082Yp = N3.frac (8475126290045720611) (8598142978126008200) := by simp only [q11EdgeS004G003082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (8598142978126008200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (8598142978126008200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8475126290045720611 : Int) * 8598142978126008200 = (8475126290045720611 : Int) * 8598142978126008200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G003082C) = q11EdgeS004G003082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
