/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.EdgeContract082
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.Family.S002G031.LiteralCoordinates
@[expose] public section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000000
namespace Li2Lean.P0.Q11Data
open Li2Lean.P0.CA.Contour
open Li2Lean.P0.CA.Contour.QI
open Li2Lean.P0.ConfigLogTaylor
def q11EdgeS002G031082X : Rat := ((19242368984993591369 : Rat) / 8058795039989405000)
def q11EdgeS002G031082Y : Rat := ((314109315600000 : Rat) / 1611759007997881)
def q11EdgeS002G031082Xp : Rat := ((-350677675224000 : Rat) / 1611759007997881)
def q11EdgeS002G031082Yp : Rat := ((363707187168485251 : Rat) / 322351801599576200)
theorem q11EdgeS002G031082X_exact : ellXq q11LiteralS002G031082C = q11EdgeS002G031082X := by
  have hBridge1 : q11LiteralS002G031082C = N3.frac (1588240992002119) (1611759007997881) := by simp only [q11LiteralS002G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((11281 : Rat) / 10000) = N3.frac (11281) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : ((12783 : Rat) / 10000) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (16117590079978810000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12783 : Int) * (1588240992002119 : Int) * (16117590079978810000 : Int) = (20302484600763087177 : Int) * 10000 * 1611759007997881 := by decide +kernel
  have hBridge8 : (((12783 : Rat) / 10000) * q11LiteralS002G031082C) = N3.frac (20302484600763087177) (16117590079978810000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge1).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hInt9 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (16117590079978810000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (8058795039989405000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((11281 : Int) * 16117590079978810000 + (20302484600763087177 : Int) * 10000) * (8058795039989405000 : Int) = (19242368984993591369 : Int) * 10000 * 16117590079978810000 := by decide +kernel
  have hBridge13 : (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G031082C)) = N3.frac (19242368984993591369) (8058795039989405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge2 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hBridge14 : ellXq q11LiteralS002G031082C = (((11281 : Rat) / 10000) + (((12783 : Rat) / 10000) * q11LiteralS002G031082C)) := by unfold ellXq <;> rfl
  have hBridge15 : ellXq q11LiteralS002G031082C = N3.frac (19242368984993591369) (8058795039989405000) := hBridge14.trans hBridge13
  have hBridge16 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := by simp only [q11EdgeS002G031082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt17 : (8058795039989405000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8058795039989405000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (19242368984993591369 : Int) * 8058795039989405000 = (19242368984993591369 : Int) * 8058795039989405000 := by decide +kernel
  have hBridge20 : ellXq q11LiteralS002G031082C = q11EdgeS002G031082X := by simpa only [hBridge15, hBridge16] using N3.eq hInt17 hInt18 hInt19
  exact hBridge20
theorem q11EdgeS002G031082Y_exact : ellYq q11LiteralS002G031082S = q11EdgeS002G031082Y := by
  have hBridge1 : q11LiteralS002G031082S = N3.frac (274331280000000) (1611759007997881) := by simp only [q11LiteralS002G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : ((229 : Rat) / 200) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (274331280000000 : Int) * (1611759007997881 : Int) = (314109315600000 : Int) * 200 * 1611759007997881 := by decide +kernel
  have hBridge7 : (((229 : Rat) / 200) * q11LiteralS002G031082S) = N3.frac (314109315600000) (1611759007997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge1).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : ellYq q11LiteralS002G031082S = (((229 : Rat) / 200) * q11LiteralS002G031082S) := by unfold ellYq <;> rfl
  have hBridge9 : ellYq q11LiteralS002G031082S = N3.frac (314109315600000) (1611759007997881) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := by simp only [q11EdgeS002G031082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt11 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (314109315600000 : Int) * 1611759007997881 = (314109315600000 : Int) * 1611759007997881 := by decide +kernel
  have hBridge14 : ellYq q11LiteralS002G031082S = q11EdgeS002G031082Y := by simpa only [hBridge9, hBridge10] using N3.eq hInt11 hInt12 hInt13
  exact hBridge14
theorem q11EdgeS002G031082Xp_exact : -(12783 / 10000 : Rat) * q11LiteralS002G031082S = q11EdgeS002G031082Xp := by
  have hBridge1 : (12783 / 10000 : Rat) = N3.frac (12783) (10000) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (-(12783 / 10000 : Rat)) = N3.frac (-12783) (10000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (12783) (10000))
  have hBridge3 : q11LiteralS002G031082S = N3.frac (274331280000000) (1611759007997881) := by simp only [q11LiteralS002G031082S, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (10000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-12783 : Int) * (274331280000000 : Int) * (1611759007997881 : Int) = (-350677675224000 : Int) * 10000 * 1611759007997881 := by decide +kernel
  have hBridge8 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G031082S) = N3.frac (-350677675224000) (1611759007997881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : q11EdgeS002G031082Xp = N3.frac (-350677675224000) (1611759007997881) := by simp only [q11EdgeS002G031082Xp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-350677675224000 : Int) * 1611759007997881 = (-350677675224000 : Int) * 1611759007997881 := by decide +kernel
  have hBridge13 : ((-(12783 / 10000 : Rat)) * q11LiteralS002G031082S) = q11EdgeS002G031082Xp := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
theorem q11EdgeS002G031082Yp_exact : (229 / 200 : Rat) * q11LiteralS002G031082C = q11EdgeS002G031082Yp := by
  have hBridge1 : (229 / 200 : Rat) = N3.frac (229) (200) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11LiteralS002G031082C = N3.frac (1588240992002119) (1611759007997881) := by simp only [q11LiteralS002G031082C, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1611759007997881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (322351801599576200 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (229 : Int) * (1588240992002119 : Int) * (322351801599576200 : Int) = (363707187168485251 : Int) * 200 * 1611759007997881 := by decide +kernel
  have hBridge7 : ((229 / 200 : Rat) * q11LiteralS002G031082C) = N3.frac (363707187168485251) (322351801599576200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge2).trans (N3.mul hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082Yp = N3.frac (363707187168485251) (322351801599576200) := by simp only [q11EdgeS002G031082Yp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (322351801599576200 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (322351801599576200 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (363707187168485251 : Int) * 322351801599576200 = (363707187168485251 : Int) * 322351801599576200 := by decide +kernel
  have hBridge12 : ((229 / 200 : Rat) * q11LiteralS002G031082C) = q11EdgeS002G031082Yp := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12

end Li2Lean.P0.Q11Data
end
