/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G039.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G039082X : Rat := ((3006413892429597038281 : Rat) / 1260559970508674845000)
def q11EdgeS002G039082Y : Rat := ((52620120365000000 : Rat) / 252111994101734969)
def q11EdgeS002G039082Xp : Rat := ((-58746113417100000 : Rat) / 252111994101734969)
def q11EdgeS002G039082Yp : Rat := ((56766353350702692099 : Rat) / 50422398820346993800)
theorem q11EdgeS002G039082X_exact : ellXq q11LiteralS002G039082C = q11EdgeS002G039082X := by
  have hBridge1 : q11LiteralS002G039082C = N3.frac (247888005898265031) (252111994101734969) := by simp only [q11LiteralS002G039082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2521119941017349690000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (247888005898265031 : Int) * (2521119941017349690000 : Int) = (3168752379397521891273 : Int) * 10000 * 252111994101734969 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G039082C) = N3.frac (3168752379397521891273) (2521119941017349690000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2521119941017349690000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1260559970508674845000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2521119941017349690000 + (3168752379397521891273 : Int) * 10000) * (1260559970508674845000 : Int) = (3006413892429597038281 : Int) * 10000 * 2521119941017349690000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G039082C)) = N3.frac (3006413892429597038281) (1260559970508674845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G039082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G039082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G039082C = N3.frac (3006413892429597038281) (1260559970508674845000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G039082X = N3.frac (3006413892429597038281) (1260559970508674845000) := by simp only [q11EdgeS002G039082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1260559970508674845000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1260559970508674845000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3006413892429597038281 : Int) * 1260559970508674845000 = (3006413892429597038281 : Int) * 1260559970508674845000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G039082C = q11EdgeS002G039082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G039082Y_exact : ellYq q11LiteralS002G039082S = q11EdgeS002G039082Y := by
  have hBridge1 : q11LiteralS002G039082S = N3.frac (45956437000000000) (252111994101734969) := by simp only [q11LiteralS002G039082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (45956437000000000 : Int) * (252111994101734969 : Int) = (52620120365000000 : Int) * 200 * 252111994101734969 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G039082S) = N3.frac (52620120365000000) (252111994101734969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G039082S = (((229 : Rat) / 200) * q11LiteralS002G039082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G039082S = N3.frac (52620120365000000) (252111994101734969) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G039082Y = N3.frac (52620120365000000) (252111994101734969) := by simp only [q11EdgeS002G039082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52620120365000000 : Int) * 252111994101734969 = (52620120365000000 : Int) * 252111994101734969 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G039082S = q11EdgeS002G039082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G039082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G039082S = q11EdgeS002G039082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G039082S = N3.frac (45956437000000000) (252111994101734969) := by simp only [q11LiteralS002G039082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (45956437000000000 : Int) * (252111994101734969 : Int) = (-58746113417100000 : Int) * 10000 * 252111994101734969 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G039082S) = N3.frac (-58746113417100000) (252111994101734969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G039082Xp = N3.frac (-58746113417100000) (252111994101734969) := by simp only [q11EdgeS002G039082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-58746113417100000 : Int) * 252111994101734969 = (-58746113417100000 : Int) * 252111994101734969 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G039082S) = q11EdgeS002G039082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G039082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G039082C = q11EdgeS002G039082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G039082C = N3.frac (247888005898265031) (252111994101734969) := by simp only [q11LiteralS002G039082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (252111994101734969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50422398820346993800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (247888005898265031 : Int) * (50422398820346993800 : Int) = (56766353350702692099 : Int) * 200 * 252111994101734969 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G039082C) = N3.frac (56766353350702692099) (50422398820346993800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G039082Yp = N3.frac (56766353350702692099) (50422398820346993800) := by simp only [q11EdgeS002G039082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50422398820346993800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50422398820346993800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (56766353350702692099 : Int) * 50422398820346993800 = (56766353350702692099 : Int) * 50422398820346993800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G039082C) = q11EdgeS002G039082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
