/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S005G001.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS005G001082X : Rat := ((11639648491136844135241 : Rat) / 7612193800686790045000)
def q11EdgeS005G001082Y : Rat := ((1655210289370000000 : Rat) / 1522438760137358009)
def q11EdgeS005G001082Xp : Rat := ((-1847908570219800000 : Rat) / 1522438760137358009)
def q11EdgeS005G001082Yp : Rat := ((109361523928545015939 : Rat) / 304487752027471601800)
theorem q11EdgeS005G001082X_exact : ellXq q11LiteralS005G001082C = q11EdgeS005G001082X := by
  have hBridge1 : q11LiteralS005G001082C = N3.frac (477561239862641991) (1522438760137358009) := by simp only [q11LiteralS005G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (15224387601373580090000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (477561239862641991 : Int) * (15224387601373580090000 : Int) = (6104665329164152570953 : Int) * 10000 * 1522438760137358009 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS005G001082C) = N3.frac (6104665329164152570953) (15224387601373580090000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (15224387601373580090000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 15224387601373580090000 + (6104665329164152570953 : Int) * 10000) * (7612193800686790045000 : Int) = (11639648491136844135241 : Int) * 10000 * 15224387601373580090000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G001082C)) = N3.frac (11639648491136844135241) (7612193800686790045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS005G001082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS005G001082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS005G001082C = N3.frac (11639648491136844135241) (7612193800686790045000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS005G001082X = N3.frac (11639648491136844135241) (7612193800686790045000) := by simp only [q11EdgeS005G001082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (7612193800686790045000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11639648491136844135241 : Int) * 7612193800686790045000 = (11639648491136844135241 : Int) * 7612193800686790045000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS005G001082C = q11EdgeS005G001082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS005G001082Y_exact : ellYq q11LiteralS005G001082S = q11EdgeS005G001082Y := by
  have hBridge1 : q11LiteralS005G001082S = N3.frac (1445598506000000000) (1522438760137358009) := by simp only [q11LiteralS005G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1445598506000000000 : Int) * (1522438760137358009 : Int) = (1655210289370000000 : Int) * 200 * 1522438760137358009 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS005G001082S) = N3.frac (1655210289370000000) (1522438760137358009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS005G001082S = (((229 : Rat) / 200) * q11LiteralS005G001082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS005G001082S = N3.frac (1655210289370000000) (1522438760137358009) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS005G001082Y = N3.frac (1655210289370000000) (1522438760137358009) := by simp only [q11EdgeS005G001082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1655210289370000000 : Int) * 1522438760137358009 = (1655210289370000000 : Int) * 1522438760137358009 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS005G001082S = q11EdgeS005G001082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS005G001082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS005G001082S = q11EdgeS005G001082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS005G001082S = N3.frac (1445598506000000000) (1522438760137358009) := by simp only [q11LiteralS005G001082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (1445598506000000000 : Int) * (1522438760137358009 : Int) = (-1847908570219800000 : Int) * 10000 * 1522438760137358009 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G001082S) = N3.frac (-1847908570219800000) (1522438760137358009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS005G001082Xp = N3.frac (-1847908570219800000) (1522438760137358009) := by simp only [q11EdgeS005G001082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1847908570219800000 : Int) * 1522438760137358009 = (-1847908570219800000 : Int) * 1522438760137358009 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS005G001082S) = q11EdgeS005G001082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS005G001082Yp_exact : (229 / 200 : Rat) * q11LiteralS005G001082C = q11EdgeS005G001082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS005G001082C = N3.frac (477561239862641991) (1522438760137358009) := by simp only [q11LiteralS005G001082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1522438760137358009 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (477561239862641991 : Int) * (304487752027471601800 : Int) = (109361523928545015939 : Int) * 200 * 1522438760137358009 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS005G001082C) = N3.frac (109361523928545015939) (304487752027471601800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G001082Yp = N3.frac (109361523928545015939) (304487752027471601800) := by simp only [q11EdgeS005G001082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (304487752027471601800 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (109361523928545015939 : Int) * 304487752027471601800 = (109361523928545015939 : Int) * 304487752027471601800 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS005G001082C) = q11EdgeS005G001082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
