/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S003G010.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS003G010082X : Rat := ((751470202252113305209 : Rat) / 316027281943320205000)
def q11EdgeS003G010082Y : Rat := ((15205845602500000 : Rat) / 63205456388664041)
def q11EdgeS003G010082Xp : Rat := ((-16976098195350000 : Rat) / 63205456388664041)
def q11EdgeS003G010082Yp : Rat := ((14150950486995934611 : Rat) / 12641091277732808200)
theorem q11EdgeS003G010082X_exact : ellXq q11LiteralS003G010082C = q11EdgeS003G010082X := by
  have hBridge1 : q11LiteralS003G010082C = N3.frac (61794543611335959) (63205456388664041) := by simp only [q11LiteralS003G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (632054563886640410000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (61794543611335959 : Int) * (632054563886640410000 : Int) = (789919650983707563897 : Int) * 10000 * 63205456388664041 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS003G010082C) = N3.frac (789919650983707563897) (632054563886640410000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (632054563886640410000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (316027281943320205000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 632054563886640410000 + (789919650983707563897 : Int) * 10000) * (316027281943320205000 : Int) = (751470202252113305209 : Int) * 10000 * 632054563886640410000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G010082C)) = N3.frac (751470202252113305209) (316027281943320205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS003G010082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS003G010082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS003G010082C = N3.frac (751470202252113305209) (316027281943320205000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS003G010082X = N3.frac (751470202252113305209) (316027281943320205000) := by simp only [q11EdgeS003G010082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (316027281943320205000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (316027281943320205000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (751470202252113305209 : Int) * 316027281943320205000 = (751470202252113305209 : Int) * 316027281943320205000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS003G010082C = q11EdgeS003G010082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS003G010082Y_exact : ellYq q11LiteralS003G010082S = q11EdgeS003G010082Y := by
  have hBridge1 : q11LiteralS003G010082S = N3.frac (13280214500000000) (63205456388664041) := by simp only [q11LiteralS003G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (13280214500000000 : Int) * (63205456388664041 : Int) = (15205845602500000 : Int) * 200 * 63205456388664041 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS003G010082S) = N3.frac (15205845602500000) (63205456388664041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS003G010082S = (((229 : Rat) / 200) * q11LiteralS003G010082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS003G010082S = N3.frac (15205845602500000) (63205456388664041) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS003G010082Y = N3.frac (15205845602500000) (63205456388664041) := by simp only [q11EdgeS003G010082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (15205845602500000 : Int) * 63205456388664041 = (15205845602500000 : Int) * 63205456388664041 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS003G010082S = q11EdgeS003G010082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS003G010082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS003G010082S = q11EdgeS003G010082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS003G010082S = N3.frac (13280214500000000) (63205456388664041) := by simp only [q11LiteralS003G010082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (13280214500000000 : Int) * (63205456388664041 : Int) = (-16976098195350000 : Int) * 10000 * 63205456388664041 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G010082S) = N3.frac (-16976098195350000) (63205456388664041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS003G010082Xp = N3.frac (-16976098195350000) (63205456388664041) := by simp only [q11EdgeS003G010082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-16976098195350000 : Int) * 63205456388664041 = (-16976098195350000 : Int) * 63205456388664041 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS003G010082S) = q11EdgeS003G010082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS003G010082Yp_exact : (229 / 200 : Rat) * q11LiteralS003G010082C = q11EdgeS003G010082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS003G010082C = N3.frac (61794543611335959) (63205456388664041) := by simp only [q11LiteralS003G010082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (63205456388664041 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12641091277732808200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (61794543611335959 : Int) * (12641091277732808200 : Int) = (14150950486995934611 : Int) * 200 * 63205456388664041 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS003G010082C) = N3.frac (14150950486995934611) (12641091277732808200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G010082Yp = N3.frac (14150950486995934611) (12641091277732808200) := by simp only [q11EdgeS003G010082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (12641091277732808200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12641091277732808200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (14150950486995934611 : Int) * 12641091277732808200 = (14150950486995934611 : Int) * 12641091277732808200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS003G010082C) = q11EdgeS003G010082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
