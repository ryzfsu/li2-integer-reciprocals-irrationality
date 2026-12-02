/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G002.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G002082X : Rat := ((3007999309695466939129 : Rat) / 1250004595902350605000)
def q11EdgeS000G002082Y : Rat := ((1097756155000000 : Rat) / 250000919180470121)
def q11EdgeS000G002082Xp : Rat := ((-1225556063700000 : Rat) / 250000919180470121)
def q11EdgeS000G002082Yp : Rat := ((57249789507672342291 : Rat) / 50000183836094024200)
theorem q11EdgeS000G002082X_exact : ellXq q11LiteralS000G002082C = q11EdgeS000G002082X := by
  have hBridge1 : q11LiteralS000G002082C = N3.frac (249999080819529879) (250000919180470121) := by simp only [q11LiteralS000G002082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (2500009191804701210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (249999080819529879 : Int) * (2500009191804701210000 : Int) = (3195738250116050443257 : Int) * 10000 * 250000919180470121 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G002082C) = N3.frac (3195738250116050443257) (2500009191804701210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2500009191804701210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1250004595902350605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 2500009191804701210000 + (3195738250116050443257 : Int) * 10000) * (1250004595902350605000 : Int) = (3007999309695466939129 : Int) * 10000 * 2500009191804701210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G002082C)) = N3.frac (3007999309695466939129) (1250004595902350605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G002082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G002082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G002082C = N3.frac (3007999309695466939129) (1250004595902350605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G002082X = N3.frac (3007999309695466939129) (1250004595902350605000) := by simp only [q11EdgeS000G002082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (1250004595902350605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1250004595902350605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3007999309695466939129 : Int) * 1250004595902350605000 = (3007999309695466939129 : Int) * 1250004595902350605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G002082C = q11EdgeS000G002082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G002082Y_exact : ellYq q11LiteralS000G002082S = q11EdgeS000G002082Y := by
  have hBridge1 : q11LiteralS000G002082S = N3.frac (958739000000000) (250000919180470121) := by simp only [q11LiteralS000G002082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (958739000000000 : Int) * (250000919180470121 : Int) = (1097756155000000 : Int) * 200 * 250000919180470121 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G002082S) = N3.frac (1097756155000000) (250000919180470121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G002082S = (((229 : Rat) / 200) * q11LiteralS000G002082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G002082S = N3.frac (1097756155000000) (250000919180470121) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G002082Y = N3.frac (1097756155000000) (250000919180470121) := by simp only [q11EdgeS000G002082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1097756155000000 : Int) * 250000919180470121 = (1097756155000000 : Int) * 250000919180470121 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G002082S = q11EdgeS000G002082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G002082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G002082S = q11EdgeS000G002082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G002082S = N3.frac (958739000000000) (250000919180470121) := by simp only [q11LiteralS000G002082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (958739000000000 : Int) * (250000919180470121 : Int) = (-1225556063700000 : Int) * 10000 * 250000919180470121 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G002082S) = N3.frac (-1225556063700000) (250000919180470121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G002082Xp = N3.frac (-1225556063700000) (250000919180470121) := by simp only [q11EdgeS000G002082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1225556063700000 : Int) * 250000919180470121 = (-1225556063700000 : Int) * 250000919180470121 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G002082S) = q11EdgeS000G002082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G002082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G002082C = q11EdgeS000G002082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G002082C = N3.frac (249999080819529879) (250000919180470121) := by simp only [q11LiteralS000G002082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (250000919180470121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (50000183836094024200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (249999080819529879 : Int) * (50000183836094024200 : Int) = (57249789507672342291 : Int) * 200 * 250000919180470121 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G002082C) = N3.frac (57249789507672342291) (50000183836094024200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G002082Yp = N3.frac (57249789507672342291) (50000183836094024200) := by simp only [q11EdgeS000G002082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (50000183836094024200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (50000183836094024200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (57249789507672342291 : Int) * 50000183836094024200 = (57249789507672342291 : Int) * 50000183836094024200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G002082C) = q11EdgeS000G002082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
