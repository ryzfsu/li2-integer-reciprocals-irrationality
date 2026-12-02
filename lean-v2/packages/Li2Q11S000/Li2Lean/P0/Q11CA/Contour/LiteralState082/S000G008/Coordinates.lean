/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S000G008.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS000G008082X : Rat := ((12031968079478216980129 : Rat) / 5000212520118395605000)
def q11EdgeS000G008082Y : Rat := ((14929680190000000 : Rat) / 1000042504023679121)
def q11EdgeS000G008082Xp : Rat := ((-16667781822600000 : Rat) / 1000042504023679121)
def q11EdgeS000G008082Yp : Rat := ((228990266578577481291 : Rat) / 200008500804735824200)
theorem q11EdgeS000G008082X_exact : ellXq q11LiteralS000G008082C = q11EdgeS000G008082X := by
  have hBridge1 : q11LiteralS000G008082C = N3.frac (999957495976320879) (1000042504023679121) := by simp only [q11LiteralS000G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (10000425040236791210000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (999957495976320879 : Int) * (10000425040236791210000 : Int) = (12782456671065309796257 : Int) * 10000 * 1000042504023679121 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS000G008082C) = N3.frac (12782456671065309796257) (10000425040236791210000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10000425040236791210000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5000212520118395605000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 10000425040236791210000 + (12782456671065309796257 : Int) * 10000) * (5000212520118395605000 : Int) = (12031968079478216980129 : Int) * 10000 * 10000425040236791210000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G008082C)) = N3.frac (12031968079478216980129) (5000212520118395605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS000G008082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS000G008082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS000G008082C = N3.frac (12031968079478216980129) (5000212520118395605000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := by simp only [q11EdgeS000G008082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (5000212520118395605000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5000212520118395605000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (12031968079478216980129 : Int) * 5000212520118395605000 = (12031968079478216980129 : Int) * 5000212520118395605000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS000G008082C = q11EdgeS000G008082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS000G008082Y_exact : ellYq q11LiteralS000G008082S = q11EdgeS000G008082Y := by
  have hBridge1 : q11LiteralS000G008082S = N3.frac (13039022000000000) (1000042504023679121) := by simp only [q11LiteralS000G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (13039022000000000 : Int) * (1000042504023679121 : Int) = (14929680190000000 : Int) * 200 * 1000042504023679121 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS000G008082S) = N3.frac (14929680190000000) (1000042504023679121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS000G008082S = (((229 : Rat) / 200) * q11LiteralS000G008082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS000G008082S = N3.frac (14929680190000000) (1000042504023679121) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := by simp only [q11EdgeS000G008082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14929680190000000 : Int) * 1000042504023679121 = (14929680190000000 : Int) * 1000042504023679121 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS000G008082S = q11EdgeS000G008082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS000G008082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS000G008082S = q11EdgeS000G008082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS000G008082S = N3.frac (13039022000000000) (1000042504023679121) := by simp only [q11LiteralS000G008082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (13039022000000000 : Int) * (1000042504023679121 : Int) = (-16667781822600000 : Int) * 10000 * 1000042504023679121 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G008082S) = N3.frac (-16667781822600000) (1000042504023679121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS000G008082Xp = N3.frac (-16667781822600000) (1000042504023679121) := by simp only [q11EdgeS000G008082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-16667781822600000 : Int) * 1000042504023679121 = (-16667781822600000 : Int) * 1000042504023679121 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS000G008082S) = q11EdgeS000G008082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS000G008082Yp_exact : (229 / 200 : Rat) * q11LiteralS000G008082C = q11EdgeS000G008082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS000G008082C = N3.frac (999957495976320879) (1000042504023679121) := by simp only [q11LiteralS000G008082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (200008500804735824200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (999957495976320879 : Int) * (200008500804735824200 : Int) = (228990266578577481291 : Int) * 200 * 1000042504023679121 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS000G008082C) = N3.frac (228990266578577481291) (200008500804735824200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082Yp = N3.frac (228990266578577481291) (200008500804735824200) := by simp only [q11EdgeS000G008082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (200008500804735824200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (200008500804735824200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (228990266578577481291 : Int) * 200008500804735824200 = (228990266578577481291 : Int) * 200008500804735824200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS000G008082C) = q11EdgeS000G008082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
