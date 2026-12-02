/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G008.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G008082X : Rat := ((3007739957671457523049 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082Y : Rat := ((21306275645000000 : Rat) / 250346261422826201)
def q11EdgeS001G008082Xp : Rat := ((-23786735508300000 : Rat) / 250346261422826201)
def q11EdgeS001G008082Yp : Rat := ((57170706134172799971 : Rat) / 50069252284565240200)
theorem q11EdgeS001G008082X_exact : ellXq q11LiteralS001G008082C = q11EdgeS001G008082X := by
  have hBridge1 : q11LiteralS001G008082C = N3.frac (249653738577173799) (250346261422826201) := by simp only [q11LiteralS001G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2503462614228262010000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249653738577173799 : Int) * (2503462614228262010000 : Int) = (3191323740232012672617 : Int) * 10000 * 250346261422826201 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G008082C) = N3.frac (3191323740232012672617) (2503462614228262010000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2503462614228262010000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1251731307114131005000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2503462614228262010000 + (3191323740232012672617 : Int) * 10000) * (1251731307114131005000 : Int) = (3007739957671457523049 : Int) * 10000 * 2503462614228262010000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G008082C)) = N3.frac (3007739957671457523049) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G008082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G008082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G008082C = N3.frac (3007739957671457523049) (1251731307114131005000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := by simp only [q11EdgeS001G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1251731307114131005000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1251731307114131005000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007739957671457523049 : Int) * 1251731307114131005000 = (3007739957671457523049 : Int) * 1251731307114131005000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G008082C = q11EdgeS001G008082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G008082Y_exact : ellYq q11LiteralS001G008082S = q11EdgeS001G008082Y := by
  have hBridge1 : q11LiteralS001G008082S = N3.frac (18608101000000000) (250346261422826201) := by simp only [q11LiteralS001G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (18608101000000000 : Int) * (250346261422826201 : Int) = (21306275645000000 : Int) * 200 * 250346261422826201 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G008082S) = N3.frac (21306275645000000) (250346261422826201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G008082S = (((229 : Rat) / 200) * q11LiteralS001G008082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G008082S = N3.frac (21306275645000000) (250346261422826201) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := by simp only [q11EdgeS001G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21306275645000000 : Int) * 250346261422826201 = (21306275645000000 : Int) * 250346261422826201 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G008082S = q11EdgeS001G008082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G008082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G008082S = q11EdgeS001G008082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G008082S = N3.frac (18608101000000000) (250346261422826201) := by simp only [q11LiteralS001G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (18608101000000000 : Int) * (250346261422826201 : Int) = (-23786735508300000 : Int) * 10000 * 250346261422826201 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G008082S) = N3.frac (-23786735508300000) (250346261422826201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G008082Xp = N3.frac (-23786735508300000) (250346261422826201) := by simp only [q11EdgeS001G008082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-23786735508300000 : Int) * 250346261422826201 = (-23786735508300000 : Int) * 250346261422826201 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G008082S) = q11EdgeS001G008082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G008082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G008082C = q11EdgeS001G008082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G008082C = N3.frac (249653738577173799) (250346261422826201) := by simp only [q11LiteralS001G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250346261422826201 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50069252284565240200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249653738577173799 : Int) * (50069252284565240200 : Int) = (57170706134172799971 : Int) * 200 * 250346261422826201 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G008082C) = N3.frac (57170706134172799971) (50069252284565240200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082Yp = N3.frac (57170706134172799971) (50069252284565240200) := by simp only [q11EdgeS001G008082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50069252284565240200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50069252284565240200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57170706134172799971 : Int) * 50069252284565240200 = (57170706134172799971 : Int) * 50069252284565240200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G008082C) = q11EdgeS001G008082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
