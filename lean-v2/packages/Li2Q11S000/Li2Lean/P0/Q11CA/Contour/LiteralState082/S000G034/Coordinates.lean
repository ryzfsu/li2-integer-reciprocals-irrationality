/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G034.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G034082X : Rat := ((3007868477294095732321 : Rat) / 1250875650505354645000)
def q11EdgeS000G034082Y : Rat := ((15152555585000000 : Rat) / 250175130101070929)
def q11EdgeS000G034082Xp : Rat := ((-16916604195900000 : Rat) / 250175130101070929)
def q11EdgeS000G034082Yp : Rat := ((57209895206854757259 : Rat) / 50035026020214185800)
theorem q11EdgeS000G034082X_exact : ellXq q11LiteralS000G034082C = q11EdgeS000G034082X := by
  have hBridge1 : q11LiteralS000G034082C = N3.frac (249824869898929071) (250175130101070929) := by simp only [q11LiteralS000G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2501751301010709290000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249824869898929071 : Int) * (2501751301010709290000 : Int) = (3193511311918010314593 : Int) * 10000 * 250175130101070929 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G034082C) = N3.frac (3193511311918010314593) (2501751301010709290000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2501751301010709290000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1250875650505354645000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2501751301010709290000 + (3193511311918010314593 : Int) * 10000) * (1250875650505354645000 : Int) = (3007868477294095732321 : Int) * 10000 * 2501751301010709290000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G034082C)) = N3.frac (3007868477294095732321) (1250875650505354645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G034082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G034082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G034082C = N3.frac (3007868477294095732321) (1250875650505354645000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G034082X = N3.frac (3007868477294095732321) (1250875650505354645000) := by simp only [q11EdgeS000G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1250875650505354645000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1250875650505354645000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007868477294095732321 : Int) * 1250875650505354645000 = (3007868477294095732321 : Int) * 1250875650505354645000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G034082C = q11EdgeS000G034082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G034082Y_exact : ellYq q11LiteralS000G034082S = q11EdgeS000G034082Y := by
  have hBridge1 : q11LiteralS000G034082S = N3.frac (13233673000000000) (250175130101070929) := by simp only [q11LiteralS000G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (13233673000000000 : Int) * (250175130101070929 : Int) = (15152555585000000 : Int) * 200 * 250175130101070929 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G034082S) = N3.frac (15152555585000000) (250175130101070929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G034082S = (((229 : Rat) / 200) * q11LiteralS000G034082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G034082S = N3.frac (15152555585000000) (250175130101070929) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G034082Y = N3.frac (15152555585000000) (250175130101070929) := by simp only [q11EdgeS000G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15152555585000000 : Int) * 250175130101070929 = (15152555585000000 : Int) * 250175130101070929 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G034082S = q11EdgeS000G034082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G034082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G034082S = q11EdgeS000G034082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G034082S = N3.frac (13233673000000000) (250175130101070929) := by simp only [q11LiteralS000G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (13233673000000000 : Int) * (250175130101070929 : Int) = (-16916604195900000 : Int) * 10000 * 250175130101070929 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G034082S) = N3.frac (-16916604195900000) (250175130101070929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G034082Xp = N3.frac (-16916604195900000) (250175130101070929) := by simp only [q11EdgeS000G034082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-16916604195900000 : Int) * 250175130101070929 = (-16916604195900000 : Int) * 250175130101070929 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G034082S) = q11EdgeS000G034082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G034082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G034082C = q11EdgeS000G034082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G034082C = N3.frac (249824869898929071) (250175130101070929) := by simp only [q11LiteralS000G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250175130101070929 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50035026020214185800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249824869898929071 : Int) * (50035026020214185800 : Int) = (57209895206854757259 : Int) * 200 * 250175130101070929 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G034082C) = N3.frac (57209895206854757259) (50035026020214185800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G034082Yp = N3.frac (57209895206854757259) (50035026020214185800) := by simp only [q11EdgeS000G034082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50035026020214185800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50035026020214185800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57209895206854757259 : Int) * 50035026020214185800 = (57209895206854757259 : Int) * 50035026020214185800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G034082C) = q11EdgeS000G034082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
