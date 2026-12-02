/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G004.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G004082X : Rat := ((748318969553056415249 : Rat) / 337007526277920005000)
def q11EdgeS004G004082Y : Rat := ((40081154947500000 : Rat) / 67401505255584001)
def q11EdgeS004G004082Xp : Rat := ((-44747371501650000 : Rat) / 67401505255584001)
def q11EdgeS004G004082Yp : Rat := ((13190055296471263771 : Rat) / 13480301051116800200)
theorem q11EdgeS004G004082X_exact : ellXq q11LiteralS004G004082C = q11EdgeS004G004082X := by
  have hBridge1 : q11LiteralS004G004082C = N3.frac (57598494744415999) (67401505255584001) := by simp only [q11LiteralS004G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (674015052555840010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (57598494744415999 : Int) * (674015052555840010000 : Int) = (736281558317869715217 : Int) * 10000 * 67401505255584001 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G004082C) = N3.frac (736281558317869715217) (674015052555840010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (674015052555840010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (337007526277920005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 674015052555840010000 + (736281558317869715217 : Int) * 10000) * (337007526277920005000 : Int) = (748318969553056415249 : Int) * 10000 * 674015052555840010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G004082C)) = N3.frac (748318969553056415249) (337007526277920005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G004082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G004082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G004082C = N3.frac (748318969553056415249) (337007526277920005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G004082X = N3.frac (748318969553056415249) (337007526277920005000) := by simp only [q11EdgeS004G004082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (337007526277920005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (337007526277920005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (748318969553056415249 : Int) * 337007526277920005000 = (748318969553056415249 : Int) * 337007526277920005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G004082C = q11EdgeS004G004082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G004082Y_exact : ellYq q11LiteralS004G004082S = q11EdgeS004G004082Y := by
  have hBridge1 : q11LiteralS004G004082S = N3.frac (35005375500000000) (67401505255584001) := by simp only [q11LiteralS004G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (35005375500000000 : Int) * (67401505255584001 : Int) = (40081154947500000 : Int) * 200 * 67401505255584001 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G004082S) = N3.frac (40081154947500000) (67401505255584001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G004082S = (((229 : Rat) / 200) * q11LiteralS004G004082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G004082S = N3.frac (40081154947500000) (67401505255584001) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G004082Y = N3.frac (40081154947500000) (67401505255584001) := by simp only [q11EdgeS004G004082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40081154947500000 : Int) * 67401505255584001 = (40081154947500000 : Int) * 67401505255584001 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G004082S = q11EdgeS004G004082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G004082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G004082S = q11EdgeS004G004082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G004082S = N3.frac (35005375500000000) (67401505255584001) := by simp only [q11LiteralS004G004082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (35005375500000000 : Int) * (67401505255584001 : Int) = (-44747371501650000 : Int) * 10000 * 67401505255584001 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G004082S) = N3.frac (-44747371501650000) (67401505255584001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G004082Xp = N3.frac (-44747371501650000) (67401505255584001) := by simp only [q11EdgeS004G004082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-44747371501650000 : Int) * 67401505255584001 = (-44747371501650000 : Int) * 67401505255584001 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G004082S) = q11EdgeS004G004082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G004082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G004082C = q11EdgeS004G004082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G004082C = N3.frac (57598494744415999) (67401505255584001) := by simp only [q11LiteralS004G004082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67401505255584001 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (13480301051116800200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (57598494744415999 : Int) * (13480301051116800200 : Int) = (13190055296471263771 : Int) * 200 * 67401505255584001 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G004082C) = N3.frac (13190055296471263771) (13480301051116800200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G004082Yp = N3.frac (13190055296471263771) (13480301051116800200) := by simp only [q11EdgeS004G004082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (13480301051116800200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (13480301051116800200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (13190055296471263771 : Int) * 13480301051116800200 = (13190055296471263771 : Int) * 13480301051116800200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G004082C) = q11EdgeS004G004082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
