/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S004G034.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS004G034082X : Rat := ((471360927020090350289 : Rat) / 266039101064644805000)
def q11EdgeS004G034082Y : Rat := ((52635778698000000 : Rat) / 53207820212928961)
def q11EdgeS004G034082Xp : Rat := ((-58763594680920000 : Rat) / 53207820212928961)
def q11EdgeS004G034082Yp : Rat := ((6135409171239267931 : Rat) / 10641564042585792200)
theorem q11EdgeS004G034082X_exact : ellXq q11LiteralS004G034082C = q11EdgeS004G034082X := by
  have hBridge1 : q11LiteralS004G034082C = N3.frac (26792179787071039) (53207820212928961) := by simp only [q11LiteralS004G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (532078202129289610000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (26792179787071039 : Int) * (532078202129289610000 : Int) = (342484434218129091537 : Int) * 10000 * 53207820212928961 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS004G034082C) = N3.frac (342484434218129091537) (532078202129289610000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (532078202129289610000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (266039101064644805000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 532078202129289610000 + (342484434218129091537 : Int) * 10000) * (266039101064644805000 : Int) = (471360927020090350289 : Int) * 10000 * 532078202129289610000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G034082C)) = N3.frac (471360927020090350289) (266039101064644805000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS004G034082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS004G034082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS004G034082C = N3.frac (471360927020090350289) (266039101064644805000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS004G034082X = N3.frac (471360927020090350289) (266039101064644805000) := by simp only [q11EdgeS004G034082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (266039101064644805000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (266039101064644805000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (471360927020090350289 : Int) * 266039101064644805000 = (471360927020090350289 : Int) * 266039101064644805000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS004G034082C = q11EdgeS004G034082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS004G034082Y_exact : ellYq q11LiteralS004G034082S = q11EdgeS004G034082Y := by
  have hBridge1 : q11LiteralS004G034082S = N3.frac (45970112400000000) (53207820212928961) := by simp only [q11LiteralS004G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (45970112400000000 : Int) * (53207820212928961 : Int) = (52635778698000000 : Int) * 200 * 53207820212928961 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS004G034082S) = N3.frac (52635778698000000) (53207820212928961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS004G034082S = (((229 : Rat) / 200) * q11LiteralS004G034082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS004G034082S = N3.frac (52635778698000000) (53207820212928961) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS004G034082Y = N3.frac (52635778698000000) (53207820212928961) := by simp only [q11EdgeS004G034082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (52635778698000000 : Int) * 53207820212928961 = (52635778698000000 : Int) * 53207820212928961 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS004G034082S = q11EdgeS004G034082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS004G034082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS004G034082S = q11EdgeS004G034082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS004G034082S = N3.frac (45970112400000000) (53207820212928961) := by simp only [q11LiteralS004G034082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (45970112400000000 : Int) * (53207820212928961 : Int) = (-58763594680920000 : Int) * 10000 * 53207820212928961 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G034082S) = N3.frac (-58763594680920000) (53207820212928961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS004G034082Xp = N3.frac (-58763594680920000) (53207820212928961) := by simp only [q11EdgeS004G034082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-58763594680920000 : Int) * 53207820212928961 = (-58763594680920000 : Int) * 53207820212928961 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS004G034082S) = q11EdgeS004G034082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS004G034082Yp_exact : (229 / 200 : Rat) * q11LiteralS004G034082C = q11EdgeS004G034082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS004G034082C = N3.frac (26792179787071039) (53207820212928961) := by simp only [q11LiteralS004G034082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (53207820212928961 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (10641564042585792200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (26792179787071039 : Int) * (10641564042585792200 : Int) = (6135409171239267931 : Int) * 200 * 53207820212928961 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS004G034082C) = N3.frac (6135409171239267931) (10641564042585792200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G034082Yp = N3.frac (6135409171239267931) (10641564042585792200) := by simp only [q11EdgeS004G034082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (10641564042585792200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (10641564042585792200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6135409171239267931 : Int) * 10641564042585792200 = (6135409171239267931 : Int) * 10641564042585792200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS004G034082C) = q11EdgeS004G034082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
