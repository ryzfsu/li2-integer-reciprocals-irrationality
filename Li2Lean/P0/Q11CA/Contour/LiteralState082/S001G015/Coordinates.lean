/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S001G015.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS001G015082X : Rat := ((12030637518508880015441 : Rat) / 5009071115120639045000)
def q11EdgeS001G015082Y : Rat := ((97539566130000000 : Rat) / 1001814223024127809)
def q11EdgeS001G015082Xp : Rat := ((-108895045750200000 : Rat) / 1001814223024127809)
def q11EdgeS001G015082Yp : Rat := ((228584542927474731739 : Rat) / 200362844604825561800)
theorem q11EdgeS001G015082X_exact : ellXq q11LiteralS001G015082C = q11EdgeS001G015082X := by
  have hBridge1 : q11LiteralS001G015082C = N3.frac (998185776975872191) (1001814223024127809) := by simp only [q11LiteralS001G015082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10018142230241278090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (998185776975872191 : Int) * (10018142230241278090000 : Int) = (12759808787082574217553 : Int) * 10000 * 1001814223024127809 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS001G015082C) = N3.frac (12759808787082574217553) (10018142230241278090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10018142230241278090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5009071115120639045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10018142230241278090000 + (12759808787082574217553 : Int) * 10000) * (5009071115120639045000 : Int) = (12030637518508880015441 : Int) * 10000 * 10018142230241278090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G015082C)) = N3.frac (12030637518508880015441) (5009071115120639045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS001G015082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS001G015082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS001G015082C = N3.frac (12030637518508880015441) (5009071115120639045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS001G015082X = N3.frac (12030637518508880015441) (5009071115120639045000) := by simp only [q11EdgeS001G015082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5009071115120639045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5009071115120639045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12030637518508880015441 : Int) * 5009071115120639045000 = (12030637518508880015441 : Int) * 5009071115120639045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS001G015082C = q11EdgeS001G015082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS001G015082Y_exact : ellYq q11LiteralS001G015082S = q11EdgeS001G015082Y := by
  have hBridge1 : q11LiteralS001G015082S = N3.frac (85187394000000000) (1001814223024127809) := by simp only [q11LiteralS001G015082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (85187394000000000 : Int) * (1001814223024127809 : Int) = (97539566130000000 : Int) * 200 * 1001814223024127809 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS001G015082S) = N3.frac (97539566130000000) (1001814223024127809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS001G015082S = (((229 : Rat) / 200) * q11LiteralS001G015082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS001G015082S = N3.frac (97539566130000000) (1001814223024127809) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G015082Y = N3.frac (97539566130000000) (1001814223024127809) := by simp only [q11EdgeS001G015082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (97539566130000000 : Int) * 1001814223024127809 = (97539566130000000 : Int) * 1001814223024127809 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS001G015082S = q11EdgeS001G015082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS001G015082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS001G015082S = q11EdgeS001G015082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS001G015082S = N3.frac (85187394000000000) (1001814223024127809) := by simp only [q11LiteralS001G015082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (85187394000000000 : Int) * (1001814223024127809 : Int) = (-108895045750200000 : Int) * 10000 * 1001814223024127809 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G015082S) = N3.frac (-108895045750200000) (1001814223024127809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS001G015082Xp = N3.frac (-108895045750200000) (1001814223024127809) := by simp only [q11EdgeS001G015082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-108895045750200000 : Int) * 1001814223024127809 = (-108895045750200000 : Int) * 1001814223024127809 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS001G015082S) = q11EdgeS001G015082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS001G015082Yp_exact : (229 / 200 : Rat) * q11LiteralS001G015082C = q11EdgeS001G015082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS001G015082C = N3.frac (998185776975872191) (1001814223024127809) := by simp only [q11LiteralS001G015082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1001814223024127809 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200362844604825561800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (998185776975872191 : Int) * (200362844604825561800 : Int) = (228584542927474731739 : Int) * 200 * 1001814223024127809 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS001G015082C) = N3.frac (228584542927474731739) (200362844604825561800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G015082Yp = N3.frac (228584542927474731739) (200362844604825561800) := by simp only [q11EdgeS001G015082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200362844604825561800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200362844604825561800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228584542927474731739 : Int) * 200362844604825561800 = (228584542927474731739 : Int) * 200362844604825561800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS001G015082C) = q11EdgeS001G015082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
