/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G016.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G016082X : Rat := ((102576060283644899729 : Rat) / 168135417552297605000)
def q11EdgeS005G016082Y : Rat := ((35199827931000000 : Rat) / 33627083510459521)
def q11EdgeS005G016082Xp : Rat := ((-39297764230740000 : Rat) / 33627083510459521)
def q11EdgeS005G016082Yp : Rat := ((-3120602123895230309 : Rat) / 6725416702091904200)
theorem q11EdgeS005G016082X_exact : ellXq q11LiteralS005G016082C = q11EdgeS005G016082X := by
  have hBridge1 : q11LiteralS005G016082C = N3.frac (-13627083510459521) (33627083510459521) := by simp only [q11LiteralS005G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (336270835104595210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (-13627083510459521 : Int) * (336270835104595210000 : Int) = (-174195008514204056943 : Int) * 10000 * 33627083510459521 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G016082C) = N3.frac (-174195008514204056943) (336270835104595210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (336270835104595210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 336270835104595210000 + (-174195008514204056943 : Int) * 10000) * (168135417552297605000 : Int) = (102576060283644899729 : Int) * 10000 * 336270835104595210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G016082C)) = N3.frac (102576060283644899729) (168135417552297605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G016082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G016082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G016082C = N3.frac (102576060283644899729) (168135417552297605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G016082X = N3.frac (102576060283644899729) (168135417552297605000) := by simp only [q11EdgeS005G016082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (168135417552297605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (102576060283644899729 : Int) * 168135417552297605000 = (102576060283644899729 : Int) * 168135417552297605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G016082C = q11EdgeS005G016082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G016082Y_exact : ellYq q11LiteralS005G016082S = q11EdgeS005G016082Y := by
  have hBridge1 : q11LiteralS005G016082S = N3.frac (30742207800000000) (33627083510459521) := by simp only [q11LiteralS005G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (30742207800000000 : Int) * (33627083510459521 : Int) = (35199827931000000 : Int) * 200 * 33627083510459521 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G016082S) = N3.frac (35199827931000000) (33627083510459521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G016082S = (((229 : Rat) / 200) * q11LiteralS005G016082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G016082S = N3.frac (35199827931000000) (33627083510459521) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G016082Y = N3.frac (35199827931000000) (33627083510459521) := by simp only [q11EdgeS005G016082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (35199827931000000 : Int) * 33627083510459521 = (35199827931000000 : Int) * 33627083510459521 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G016082S = q11EdgeS005G016082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G016082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G016082S = q11EdgeS005G016082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G016082S = N3.frac (30742207800000000) (33627083510459521) := by simp only [q11LiteralS005G016082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (30742207800000000 : Int) * (33627083510459521 : Int) = (-39297764230740000 : Int) * 10000 * 33627083510459521 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G016082S) = N3.frac (-39297764230740000) (33627083510459521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G016082Xp = N3.frac (-39297764230740000) (33627083510459521) := by simp only [q11EdgeS005G016082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-39297764230740000 : Int) * 33627083510459521 = (-39297764230740000 : Int) * 33627083510459521 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G016082S) = q11EdgeS005G016082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G016082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G016082C = q11EdgeS005G016082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G016082C = N3.frac (-13627083510459521) (33627083510459521) := by simp only [q11LiteralS005G016082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33627083510459521 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (-13627083510459521 : Int) * (6725416702091904200 : Int) = (-3120602123895230309 : Int) * 200 * 33627083510459521 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G016082C) = N3.frac (-3120602123895230309) (6725416702091904200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G016082Yp = N3.frac (-3120602123895230309) (6725416702091904200) := by simp only [q11EdgeS005G016082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (6725416702091904200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-3120602123895230309 : Int) * 6725416702091904200 = (-3120602123895230309 : Int) * 6725416702091904200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G016082C) = q11EdgeS005G016082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
